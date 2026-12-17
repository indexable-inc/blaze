//! Names of a graph of crates, end to end (docs/plan/design/bottom.md, section 6): one call,
//! [`resolve_crates`], from each crate's root file to every module's finished scope.
//!
//! Per crate, after the crates it depends on: its files read through the caller's
//! [`SourceTexts`] (the library does no IO) and outlined, the module tree walked, each module's
//! text lowered to its declarations, the `CrateRoot` (extern prelude, deps, `#[macro_use]`
//! prelude, the standard prelude from the graph's rule), each record written and read back
//! (what a later crate reads is the record, never the lowering), then the name cells are
//! solved, expanding item macros as their paths become known. Lookups that leave the crate read
//! the dependency's finished scopes.
//!
//! Memory: everything is made in the one [`Alloc`] passed in and lives as long as it; texts
//! made here (expansions, paths, reasons) are leaked into it, so a caller passes a frame it
//! frees whole. The written records are copied to 16-byte aligned blocks in it before they are
//! read back in place.
//!
//! Threads: macro expansions can run in batches through the caller's [`Par`]. The declarations,
//! modules, macros, calls, enums and files added by expansions are held behind
//! blaze's named locks (`blaze_lock`, the tree's one lock home), each held for a lookup
//! or an insert, never across an expansion. Crates of one wave are resolved one after another,
//! each with the whole `Par`.
//!
//! What is refused stays refused: a procedural macro (attribute, derive or function-like) is
//! not run (the host answers `Refused`); a derive is not expanded (it writes impls, no names);
//! an eager builtin whose arguments need expanding first is noted, not driven.

use core::convert::Infallible;
use core::fmt::{self, Write as _};
use core::sync::atomic::{AtomicBool, Ordering};

use crate::shards::{CachePadded, SHARDS, ShardedReadMap, shard_of_item_key};
use crate::sync_shim::{Lock, ReadLock};

use blaze_expand::{
    BuiltinAttr, BuiltinDerive, Call, CallSite, Ctx, DefAt, ItemAttrs, ItemAttrsError, NextAttr, DefSite, Delim, Diagnostic, ExpandCx, ExpandError, Expanded,
    Export, HostAsk, HostError, HostWhy, IncludeAs, Included, LexError, LitKind, LocalInner,
    MacroDefinition, Place as HostPlace, PlaceOf, ProcCall, Produced, Raw, Spacing, TokenKind,
    TokenStream, expand, lex, CallKind, Inside, NestedCall, NestedKind, call_key,
};
use blaze_format::FormatError;
use blaze_hash::HashMap;
use blaze_hash::cap::{Map, Set};
use blaze_id::{ContentId, CrateItemKey, ItemKey};
use blaze_own::blaze_int::idx as u32_to_usize;
use blaze_own::cap::Vec;
use blaze_own::{Alloc, Arena, Bump, LinearGuard};
pub use blaze_own::found::{Found, Unread};
use blaze_surface::{
    Binding, BindingState, BuildError, BuiltinFn, CallShape, CrateRootBuilder, CrateRootView,
    DeclsBuilder, Def, DefKind, Edition, ExternCrateDecl, ExternTarget, ItemIndex, MacroShapes, ModuleDeclsView,
    ModuleInfo, Namespace, Origin, Rename, ScopeBuilder, SurfaceError, Visibility, WrittenVis,
};
#[cfg(feature = "build-script")]
use blaze_build_script::outputs::OutputsRef;
use blaze_unit_graph::Implicit;
use blaze_zir::{Extensions, RenderedItems, ZirSlab};
use blaze_zir::file_items::{
    Bodies, DelimToken, LitToken, Outline, TokenColumns, outline, outline_with_defaults,
    outline_with_extensions,
};

use crate::blocks::ModuleOrigin;
use crate::graph::{CrateGraph, CrateId, ExternGone, GraphCrate, GraphDep, GraphError, RootAttrs, Sysroot};
use crate::guarded::{Guarded, GuardedString, GuardedVec, guard};
use crate::names::{PathError, Unheld, VariantHit, Why, World, Written, variant_in};
use crate::task::{
    CallSrc, Cfg, Files, Fragment, FragmentTokens, ImplSrc,
    ItemText, LangSrc, Loc, LowerCx, LowerNote, Lowered, MacroBody, MacroSrc, Member, ModMade, Par,
    PreludeImport, RootInput, RootNote, RootPlan, Tree, Variant, Where,
    crate_root, crate_tools, file_attrs, file_enables_feature, lower, lower_in, walk_with_dirs,
};
use crate::task::joined;
use crate::task::ExpandPart;
pub use crate::task::{AttrOrder, ProcExport};
use crate::task::{Attrs, walk_rows};
use crate::tree_record::{TreeEnum, TreeModule, TreeRecord, TreeRecordError};
use crate::task::{ProcAttr, ProcDecls};
use blaze_surface::ProcKind;
use crate::{NameAnswer, Node, Passed, Resolved, ScopeFacts};
use crate::crate_scope::Dep;
use crate::prepares::{Kept, Prepares};

// ---------------------------------------------------------------------------------------------
// The input.

/// Where a crate's texts come from: the caller reads them (from disk, the store, a test's
/// table). Called from the fill's threads at once, for the files a macro's `mod x;` names.
pub trait SourceTexts<'a> {
    /// Optional inventory for a Blaze crate. Paths are relative to the directory
    /// containing the root file, with one optional layout prefix `src/` (use
    /// `src/src/x.rs` for a child under a literal `src` directory). Omit the root.
    /// The resolver reads selected files through [`Self::source`] in its usual path space.
    fn dir_modules(&self, _krate: usize, _root: &str) -> Result<Option<&'a [&'a str]>, Unread<'a>> {
        Ok(None)
    }

    /// A TABLE's text of the file at `path` (absolute, `/`-separated, without `.` or `..`) of
    /// the crate at `krate` (its index in the inputs), or `None` when the table has no such
    /// file: the form for a source that cannot fail to read (a test's table, the toolchain's
    /// records), reached through [`SourceTexts::source`]'s default, as [`Found::of_table`]; a
    /// source that reads a disk or a store gives [`SourceTexts::source`] itself, with its
    /// failures as [`Found::Unknown`]. PORT IN PROGRESS (2026-11-21): the walk's reads
    /// (`walked_files`, `from_tree_record`) ask `source`; the include read (`Host::include`),
    /// `file_at`, lib_features.rs and the front2 wrappers still ask this, and it goes once they
    /// and the table implementors are moved to `source`.
    fn read(&self, krate: usize, path: &str) -> Option<&'a str> {
        let _ = (krate, path);
        None
    }

    /// The text of the file at `path` of the crate at `krate`: [`Found::Known`],
    /// [`Found::Absent`] when there is no such file, or [`Found::Unknown`] when it could not
    /// be read (a permission, a read that moved, the driver): the asker fails, naming the file
    /// and the cause, and never reads it as absent (D193 point 5). By default the table's
    /// [`SourceTexts::read`].
    fn source(&self, krate: usize, path: &str) -> Found<&'a str, Unread<'a>> {
        Found::of_table(self.read(krate, path))
    }

    /// A TABLE's bytes of the file `from` reads as data ([`SourceTexts::source_data`]), as
    /// [`SourceTexts::read`] is a table's text.
    fn read_data(&self, krate: usize, from: &str, path: &str) -> Option<&'a [u8]> {
        let _ = from;
        self.read(krate, path).map(str::as_bytes)
    }

    /// The bytes of the file at `path` (as [`SourceTexts::source`]'s) that the file `from` (the
    /// calling file, absolute) reads as DATA by `include_str!` or `include_bytes!`, as
    /// [`SourceTexts::source`] answers. Data is no module: a source that records what a crate
    /// read records it as a read of the bytes, never as a module file wanting its surface
    /// (blaze-cli names.rs). By default the table's [`SourceTexts::read_data`]; a file that
    /// is not UTF-8 is then absent.
    fn source_data(&self, krate: usize, from: &str, path: &str) -> Found<&'a [u8], Unread<'a>> {
        Found::of_table(self.read_data(krate, from, path))
    }

    /// A read of a call in the crate at `krate` that left its own package and stayed inside
    /// the workspace (decision D111: allowed and reported): an include's (asked before the
    /// file is read) or a member's proc macro's (from its read list, after the run or the
    /// kept answer: `Host::run_proc_macro`). A source that files findings files it as a
    /// warning at the call (blaze-cli names/include_outside.rs). By default nothing is filed
    /// (a source with no record: a test's table).
    fn left_package(&self, krate: usize, left: crate::include_place::LeftPackage<'_>) {
        let _ = (krate, left);
    }

    /// The key the proc-macro runner knows the proc-macro crate at `krate` by (blaze-proc-macro's
    /// `hook::crate_key` of its module key): what its macros' definitions name it by. `None`:
    /// no runner has it, and each of its macros' calls is refused, one note per crate.
    fn proc_macro_key(&self, krate: usize) -> Option<CrateItemKey> {
        let _ = krate;
        None
    }

    /// The macros the built module of the proc-macro crate at `krate` declares to the host:
    /// what the crate exports, declared at its root in place of its text's `#[proc_macro*]`
    /// attributes. `Ok(None)`: no runner or unregistered crate, and the text is read.
    /// `Err(why)`: a registered proc-macro module is missing or unreadable and resolution stops
    /// with [`NamesError::ProcExports`] instead of silently falling back to text (rule 3).
    /// The list is a function of the module, whose key [`SourceTexts::proc_macro_key`] is made from.
    fn proc_exports(&self, krate: usize) -> Result<Option<&'a [ProcExport<'a>]>, &'a str> {
        let _ = krate;
        Ok(None)
    }

    /// Runs the proc macro `def` (a definition of a crate [`SourceTexts::proc_macro_key`] gave)
    /// on `call`, a call written in the crate at `krate` (its package and edition are the run's):
    /// blaze-proc-macro's hook. Without a runner every call is refused.
    fn run_proc_macro<'b>(&self, krate: usize, def: &MacroDefinition<'_>, call: ProcCall<'_>, alloc: Alloc<'b>) -> Result<Produced<'b>, HostError> {
        let _ = (krate, def, call, alloc);
        Err(REFUSED)
    }

    /// Why the proc macro `def`, called in the crate at `krate`, was refused, asked just after a
    /// run of it was ([`SourceTexts::run_proc_macro`]'s bare `HostError`): the runner's words
    /// naming the macro's crate and why its module cannot run the macro (not in the store under
    /// the key asked, does not load, exports no such macro: [`ProcUnusable::Module`]), or, its
    /// module able to, why that run stopped ([`ProcUnusable::Run`]: a sandbox limit naming the
    /// path as the macro named it, a variable, a failure). `None`: the runner kept no words, or
    /// no runner here (a test's table).
    fn proc_macro_unusable(&self, krate: usize, def: &MacroDefinition<'_>) -> Option<ProcUnusable<'a>> {
        let _ = (krate, def);
        None
    }

    /// The environment the crate at `krate` is compiled in ([`crate::crate_env::CrateEnv`]:
    /// one per unit, made by `UnitCrates::env_of`): what `env!` and `option_env!` read, the
    /// same for its items and its bodies. `None`: this source has none, and every `env!` of
    /// the crate is refused by name, never answered unset.
    fn crate_env(&self, krate: usize) -> Option<&crate::crate_env::CrateEnv<'a>> {
        let _ = krate;
        None
    }

    /// The planted bug of the attribute-path tests (rule 23,
    /// tests/attr_path_from_expansion.rs): [`AttrPlant::Spelling`] finds an attribute or derive
    /// call on its item by the path's text with the spaces taken out, as before, so a `$crate`
    /// an expansion wrote is not found. Every real source answers [`AttrPlant::None`].
    fn attr_plant(&self) -> AttrPlant {
        AttrPlant::None
    }

    /// How a derived item's derives and the attributes after them are sent (attr-order-1,
    /// tests/attr_order.rs): every real source answers [`AttrOrder::Written`], the Reference's
    /// order; [`AttrOrder::DerivesAtOnce`] is that test's planted bug.
    fn attr_order(&self) -> AttrOrder {
        AttrOrder::Written
    }

    /// Warms any one-time caller state needed before a parallel wave of proc-macro calls for
    /// crate `krate` (called sequentially on the main thread before `par.map`, never from worker
    /// threads). Default: no-op.
    fn prepare_par_proc(&self, _krate: usize, _def: &MacroDefinition<'_>) {}

    /// Thread-safe proc-macro execution for wave-batched parallel macro expansion.
    /// Returns `Some(Ok(produced))` when executed safely without touching non-`Sync` state, or
    /// `None` when unsupported or refused (in which case the sequential commit phase re-runs
    /// through [`SourceTexts::run_proc_macro`] + [`SourceTexts::proc_macro_unusable`] so error
    /// reporting is byte-identical). Default: `None`.
    fn par_proc_macro<'b>(
        &self,
        _krate: usize,
        _def: &MacroDefinition<'_>,
        _call: ProcCall<'_>,
        _alloc: Alloc<'b>,
    ) -> Option<Result<Produced<'b>, HostError>> {
        None
    }

    /// The planted bug of the body-glob test (rule 23, blaze-ladder
    /// tests/front2_body_scope_impls.rs): [`ReachPlant::Unplaced`] places no finished module
    /// for a body solve ([`crate::cells::Outside::chain`] answers `None`), so a glob of a
    /// module an expansion wrote outside the body is refused (`GlobSource`) as before D189's
    /// fix. Every real source answers [`ReachPlant::None`].
    fn reach_plant(&self) -> ReachPlant {
        ReachPlant::None
    }
}

/// Parallelism and record-writing options for per-crate name resolution (rule 83).
#[derive(Clone, Copy, Debug)]
pub struct ResolveOpts<'a> {
    /// Whether to build the crate's `inner` `CrateScope` record (`false` on the engine path,
    /// where Section 1 is omitted on disk and `out` digests `names_record` + `items_record`).
    pub write_inner: bool,
    /// Thread-safe arena for worker outputs during module lowering, declaration validation,
    /// body discovery, scope construction and macro expansion. With `None` these phases
    /// run serially on the crate's frame.
    pub parallel_bump: Option<Bump<'a>>,
    /// Number of parallel workers available to `Par::map` (`<= 1`: serial).
    pub par_workers: usize,
}

impl<'a> ResolveOpts<'a> {
    fn body_workers<'p, P: Par>(&self, par: &'p P) -> Option<(&'p P, Bump<'a>)> {
        self.parallel_bump.filter(|_| self.par_workers > 1).map(|bump| (par, bump))
    }
}

impl<'a> Default for ResolveOpts<'a> {
    fn default() -> ResolveOpts<'a> {
        ResolveOpts { write_inner: true, parallel_bump: None, par_workers: 1 }
    }
}

/// How a body solve reaches a finished module no text it reads names
/// ([`SourceTexts::reach_plant`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ReachPlant {
    /// Through its ancestors' finished scopes, from the crate's chains: the one way.
    None,
    /// The planted bug: not reached; a glob of it is refused.
    Unplaced,
    /// The planted cause of bodies × modules (blaze-ladder tests/front2_body_scope_scratch.rs):
    /// each body solve makes its crate's whole module tree at its load, as before
    /// `Cells::load_body`, and copies and indexes every file of its crate, as before
    /// `FileSet::over`; placed as [`ReachPlant::None`].
    WholeTree,
}

/// How an attribute or derive call is found among its item's attributes
/// ([`SourceTexts::attr_plant`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum AttrPlant {
    /// By the path's words (blaze-expand `same_path`): the one way.
    None,
    /// The planted bug: by the path's text, spaces taken out.
    Spelling,
}

/// One crate to resolve. Its index in the slice given to [`resolve_crates`] is its
/// [`CrateId`] in the graph, and what [`SourceTexts::read`] is told.
#[derive(Clone, Copy)]
pub struct CrateInput<'a> {
    /// Its library name: what a dependent calls it unless it renames it.
    pub name: &'a str,
    /// The key every item of it is under.
    pub key: CrateItemKey,
    /// The Rust edition its syntax is.
    pub edition: Edition,
    /// What it is given without naming it (blaze-unit-graph's `implicit`): under a blaze
    /// edition its `std` is bstd and it uses `std::prelude::blaze_2026_11`.
    pub implicit: Implicit,
    /// Its root file's path.
    pub root: &'a str,
    /// The crate's package directory in the caller's path space: a file's path in its package
    /// ([`SourceFile::package`], what records hold, D96) and its shown path (`file!()`) are both
    /// its path past this directory.
    pub shown_from: &'a str,
    /// The features turned on, sorted (the graph's record of them).
    pub features: &'a [&'a str],
    /// Its dependencies: the name it calls each, and that crate's index.
    pub deps: &'a [(&'a str, usize)],
    /// The cfg its text is lowered under, each `(name, value)`.
    pub cfg: &'a [(&'a str, Option<&'a str>)],
    /// Its build script's outputs, read in place from the script's record, when it has a
    /// script: `env!`/`include!` of `OUT_DIR` read them (their cfgs are already in `cfg`).
    #[cfg(feature = "build-script")]
    pub script: Option<OutputsRef<'a>>,
}

#[derive(Debug, Clone, Copy)]
enum SourceKind {
    Physical,
    Directory,
}

/// A file of a crate or the empty outline of a directory-only module.
#[derive(Debug)]
pub struct SourceFile<'a> {
    kind: SourceKind,
    /// Its path in the caller's path space (blaze-world's `/<tree>/...`): what the solve reads
    /// it by, never what a record holds.
    pub path: &'a str,
    /// Its path in its package, past [`CrateInput::shown_from`] (D96): what a record holds
    /// and a reader finds the file by, with the crate it reads for.
    pub package: crate::package_path::PackagePath<'a>,
    /// The path `file!()` gives: past [`CrateInput::shown_from`].
    pub shown: &'a str,
    contents: DigestedText<'a>,
    pub outline: Outline<'a>,
    /// Only the final file of a frozen record snapshot carries its path index.
    #[cfg(feature = "records")]
    record_paths: Option<&'a RecordPaths<'a>>,
}

/// The immutable source bytes paired with the digest computed for them by the solve.
/// Files and expansions expose this pair read-only, including to their record writers.
#[derive(Debug)]
pub struct DigestedText<'a> {
    pub text: &'a str,
    pub id: ContentId,
}

/// An owned outline whose columns can travel from a file worker to the crate's frame.
pub struct SharedOutline<'a>(Outline<'a>);

// SAFETY: all three parsers build owned columns in heap.local(). The underlying
// SharedAlloc supports drop on any thread. No input text or scratch is borrowed,
// and no method exposes the erased allocator.
unsafe impl Send for SharedOutline<'_> {}
// SAFETY: `SharedOutline` is immutable after construction (all `Outline` fields are plain
// value columns / `BpTree` bytes). retained_bytes reads capacities, and copy_into
// allocates copies only through its destination allocator.
unsafe impl Sync for SharedOutline<'_> {}

impl<'a> SharedOutline<'a> {
    pub fn parse(text: &str, edition: Edition, heap: blaze_own::SharedAlloc<'a>) -> Self {
        Self(outline(text, edition, heap.local()))
    }

    pub fn parse_with_defaults(text: &str, edition: Edition, defaults: Extensions, heap: blaze_own::SharedAlloc<'a>) -> Self {
        Self(outline_with_defaults(text, edition, Bodies::Skipped, defaults, heap.local()))
    }

    pub fn parse_with_extensions(text: &str, edition: Edition, extensions: Extensions, heap: blaze_own::SharedAlloc<'a>) -> Self {
        Self(outline_with_extensions(text, edition, Bodies::Skipped, extensions, heap.local()))
    }

    pub fn into_frame<'b>(self, alloc: Alloc<'b>) -> Outline<'b> {
        self.copy_into(alloc)
    }

    /// Copies the immutable outline without consuming its shared owner.
    pub fn copy_into<'b>(&self, alloc: Alloc<'b>) -> Outline<'b> {
        self.0.copy_in(alloc)
    }

    pub fn retained_bytes(&self) -> usize {
        self.0.retained_bytes()
    }
}

impl<'a> core::ops::Deref for SourceFile<'a> {
    type Target = DigestedText<'a>;

    fn deref(&self) -> &Self::Target { &self.contents }
}

/// Where an item's text is: a file of its crate, or the expansion of a macro call.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum At {
    File(u32),
    /// The expansion of the call with this key ([`CrateNames::expansions`]).
    Expansion(ItemKey),
}

/// Where an item is: its crate, the text it is in, and its entry in that text's outline.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Place {
    pub krate: usize,
    pub at: At,
    pub item: ItemIndex,
}

// ---------------------------------------------------------------------------------------------
// The output.

/// The lowered tables of a crate: of its files' texts and of every expansion made.
#[derive(Debug)]
pub struct Tables<'a> {
    pub macros: HashMap<ItemKey, MacroSrc<'a>, Alloc<'a>>,
    pub calls: HashMap<ItemKey, CallSrc<'a>, Alloc<'a>>,
    pub enums: HashMap<ItemKey, GuardedVec<'a, Variant<&'a str>>, Alloc<'a>>,
    pub impls: GuardedVec<'a, ImplSrc<'a>>,
    pub langs: GuardedVec<'a, LangSrc<'a>>,
    /// Each fragment's `use` items' places, by the fragment's key (a module's, a call's).
    pub use_locs: HashMap<ItemKey, GuardedVec<'a, Loc>, Alloc<'a>>,
    /// Each item's text, and which text it is in.
    pub texts: HashMap<ItemKey, (ItemText<'a>, At), Alloc<'a>>,
    /// The other way: the item at an entry of a text's outline.
    pub by_place: HashMap<(At, ItemIndex), ItemKey, Alloc<'a>>,
    /// Whether `by_place` is populated (false for record-only CLI solves, true for in-memory `Names`).
    track_by_place: bool,
    /// Each trait's and impl's members on under the cfg, in declaration order.
    pub members: HashMap<ItemKey, GuardedVec<'a, Member<'a>>, Alloc<'a>>,
    /// The tuple and unit structs, each its own constructor.
    pub ctors: HashMap<ItemKey, (), Alloc<'a>>,
    /// The `link_name`/`export_name` values written as macro calls, each at its item's place:
    /// expanded once the names are solved ([`crate::attr_values::value_rows`]).
    pub values: GuardedVec<'a, crate::attr_values::ValueSite<'a>>,
    /// Root-level `#[proc_macro*]` functions lowered directly or from root macro expansions,
    /// tagged with their source fragment and ordinal for deterministic harness synthesis.
    pub proc_harness: GuardedVec<'a, (At, u32, crate::task::ProcHarnessEntry<'a>)>,
}

impl<'a> Tables<'a> {
    fn new_in(alloc: Alloc<'a>) -> Tables<'a> {
        Self::with_by_place_in(alloc, true)
    }

    fn with_by_place_in(alloc: Alloc<'a>, track_by_place: bool) -> Tables<'a> {
        Tables {
            values: GuardedVec::new_in(alloc),
            proc_harness: GuardedVec::new_in(alloc),
            macros: HashMap::new_in(alloc),
            calls: HashMap::new_in(alloc),
            enums: HashMap::new_in(alloc),
            impls: GuardedVec::new_in(alloc),
            langs: GuardedVec::new_in(alloc),
            use_locs: HashMap::new_in(alloc),
            texts: HashMap::new_in(alloc),
            by_place: HashMap::new_in(alloc),
            track_by_place,
            members: HashMap::new_in(alloc),
            ctors: HashMap::new_in(alloc),
        }
    }

    /// `list` joined to `owner`'s members: an owner's body and each expansion of a call in it
    /// (in any order the fill finishes them) give a part. Kept in one order whatever the
    /// order of joining (deterministic): the body's in declaration order, then each
    /// expansion's, by its call's key, in its own declaration order.
    fn join_members(&mut self, owner: ItemKey, list: GuardedVec<'a, Member<'a>>) {
        let alloc = *self.members.allocator();
        match self.members.get_mut(&owner) {
            None => {
                self.members.insert(owner, list);
            }
            Some(have) => {
                have.extend(list);
                with alloc = alloc {
                    stable_order(have.as_mut_slice(), |a, b| (a.written_by, a.item.0).cmp(&(b.written_by, b.item.0)));
                }
            }
        }
    }

    /// A fragment's tables (not its declarations, nor the modules it made) added; `owner` is
    /// the fragment's key, `at` the text it is.
    fn add<'s>(&mut self, owner: ItemKey, at: At, part: Lowered<'a, 'a, 's>) -> GuardedVec<'s, LowerNote<'a>> {
        let Lowered { macros, calls, enums, impls, langs, use_locs, texts, members, ctors, notes, values, proc_harness, .. } = part;
        for (owner, list) in members {
            self.join_members(owner, list);
        }
        self.values.extend(values);
        // Each entry comes from a distinct item of this u32-indexed outline.
        for (entry, ord) in proc_harness.into_iter().zip(0u32..) {
            self.proc_harness.push((at, ord, entry));
        }
        self.ctors.extend(ctors.into_iter().map(|k| (k, ())));
        self.macros.extend(macros);
        // The one door a lowered call enters the tables by: its calling text is `at`
        // (crate::expansion_origins `CallInText::text`).
        self.calls.extend(calls.into_iter().map(|(call, mut src)| {
            if let Some(place) = src.place.as_mut() {
                place.text = Some(at);
            }
            (call, src)
        }));
        self.enums.extend(enums);
        self.impls.extend(impls);
        self.langs.extend(langs);
        if !use_locs.is_empty() {
            self.use_locs.insert(owner, use_locs);
        }
        for t in texts.into_iter() {
            if self.track_by_place {
                self.by_place.insert((at, t.item), t.key);
            }
            self.texts.insert(t.key, (t, at));
        }
        notes
    }

    fn merge(&mut self, other: Tables<'a>) {
        // Merge the smaller HashMap into the larger one (preserving `other`-wins semantics on any
        // key collision) so merging large expansion tables into small file tables avoids repeated
        // bump-abandoned rehashes during Stage::Publish (~60-70 MB saved on `core`).
        fn merge_map<'a, K: Eq + core::hash::Hash, V>(
            dst: &mut HashMap<K, V, Alloc<'a>>,
            mut src: HashMap<K, V, Alloc<'a>>,
        ) {
            if src.len() > dst.len() {
                let prev = core::mem::replace(dst, src);
                dst.reserve(prev.len());
                for (k, v) in prev {
                    dst.entry(k).or_insert(v);
                }
            } else {
                dst.reserve(src.len());
                for (k, v) in src.drain() {
                    dst.insert(k, v);
                }
            }
        }
        let Tables { macros, calls, enums, impls, langs, use_locs, texts, by_place, track_by_place: _, members, ctors, values, proc_harness } = other;
        if self.track_by_place {
            merge_map(&mut self.by_place, by_place);
        }
        self.values.reserve(values.len());
        self.values.extend(values);
        self.proc_harness.reserve(proc_harness.len());
        self.proc_harness.extend(proc_harness);
        if members.len() > self.members.len() {
            let prev = core::mem::replace(&mut self.members, members);
            self.members.reserve(prev.len());
            for (owner, mut list) in prev {
                match self.members.get_mut(&owner) {
                    Some(existing) => {
                        list.reserve(existing.len());
                        list.extend(existing.iter().copied());
                        *existing = list;
                    }
                    None => {
                        self.members.insert(owner, list);
                    }
                }
            }
        } else {
            self.members.reserve(members.len());
            for (owner, list) in members {
                self.join_members(owner, list);
            }
        }
        merge_map(&mut self.ctors, ctors);
        merge_map(&mut self.macros, macros);
        merge_map(&mut self.calls, calls);
        merge_map(&mut self.enums, enums);
        self.impls.reserve(impls.len());
        self.impls.extend(impls);
        self.langs.reserve(langs.len());
        self.langs.extend(langs);
        merge_map(&mut self.use_locs, use_locs);
        merge_map(&mut self.texts, texts);
    }
}

/// A module a macro wrote (or one inside it): what the walk's `Module` and its record hold
/// for a walked one.
#[derive(Debug)]
pub struct MadeModule<'a> {
    pub origin: ModuleOrigin,
    pub info: ModuleInfo<&'a str>,
    pub decls: Guarded<'a, DeclsBuilder<'a, &'a str>>,
    /// Inherited when a module is made, before the final chains are packed.
    in_body: bool,
    pub path: &'a str,
    /// Its children's directory, and what their `#[path]` is relative to.
    pub dir: &'a str,
    pub path_dir: &'a str,
    /// The text its items are in, and its own item there (`None`: the whole file).
    pub at: At,
    pub item: Option<ItemIndex>,
}

/// An expansion's text, outlined, with its origins (crate::expansion_origins: where each token
/// came from, and the call it maps to). `Err`: the text is no rendering the column places, or the
/// column could not be made: a finding in it says so, never maps by a guess.
#[derive(Debug)]
pub struct ExpansionText<'a> {
    contents: DigestedText<'a>,
    // Physical file of bodies copied into a statement-position include.
    copied_file: Option<u32>,
    pub outline: Outline<'a>,
    pub origins: Result<&'a [u8], crate::expansion_origins::OriginsError>,
    /// `origins`' column, opened and verified ONCE when the text is made
    /// ([`crate::crate_roots::column_in`], rule 74): what the marks of every head and body of
    /// this text are read by (front2 item_site.rs `marks_of_column`), never re-opened per ask.
    pub column: Result<blaze_expand::origin_column::OriginsRef<'a>, crate::crate_roots::RootsLost>,
}

impl<'a> ExpansionText<'a> {
    /// The text with its column opened once (the field's docs).
    pub fn new(text: &'a str, outline: Outline<'a>, origins: Result<&'a [u8], crate::expansion_origins::OriginsError>) -> ExpansionText<'a> {
        let column = crate::crate_roots::column_in(&origins);
        let contents = DigestedText { text, id: crate::expansions::expansion_id(text) };
        ExpansionText { contents, copied_file: None, outline, origins, column }
    }
}

impl<'a> core::ops::Deref for ExpansionText<'a> {
    type Target = DigestedText<'a>;

    fn deref(&self) -> &Self::Target { &self.contents }
}

/// Cold refusal metadata for a macro call whose expansion was refused, boxed in the crate bump
/// arena so normal expansions pay zero bytes for refusal fields (`size_of::<Expansion>()` = 24 B).
#[derive(Debug)]
pub struct ExpansionRefusal<'a> {
    /// The call's expansion was refused ([`crate::refused`]): its module's scope says so, and
    /// a name looked up behind it is unknown, never absent.
    pub refused: crate::refused::Refused<'a>,
    /// The note that refused the call (the last the solve noted for the call before it returned
    /// nothing) and the first `env!` variable the host refused during it.
    pub by: Option<(ExpandNote<'a>, Option<&'a str>)>,
}

/// A macro call's expansion: what it adds to its module. Stored compactly (24 bytes: three
/// arena-backed pointers) so `CrateNames::expansions` does not bloat to 320 B/slot.
#[derive(Debug)]
pub struct Expansion<'a> {
    /// `None` when the call wrote no declarations (a refused call, a block module's outer shell,
    /// a derive of a cfg-off item, a statement call that declares nothing).
    decls: Option<&'a DeclsBuilder<'a, &'a str>>,
    /// `None` when no text was made.
    pub made: Option<&'a ExpansionText<'a>>,
    /// `Some` only when the call's expansion was refused.
    pub refusal: Option<&'a ExpansionRefusal<'a>>,
}

impl<'a> Expansion<'a> {
    fn from_decls(decls: Guarded<'a, DeclsBuilder<'a, &'a str>>, made: Option<&'a ExpansionText<'a>>, bump: Bump<'a>) -> Expansion<'a> {
        let empty = decls.0.items.is_empty()
            && decls.0.mods.is_empty()
            && decls.0.uses.is_empty()
            && decls.0.extern_crates.is_empty()
            && decls.0.macro_rules.is_empty()
            && decls.0.calls.is_empty();
        Expansion { decls: (!empty).then(|| &bump.alloc_val(decls).0), made, refusal: None }
    }

    fn empty_with(made: Option<&'a ExpansionText<'a>>) -> Expansion<'a> {
        Expansion { decls: None, made, refusal: None }
    }

    fn from_refusal(refused: crate::refused::Refused<'a>, by: Option<(ExpandNote<'a>, Option<&'a str>)>, bump: Bump<'a>) -> Expansion<'a> {
        Expansion { decls: None, made: None, refusal: Some(bump.alloc_val(ExpansionRefusal { refused, by })) }
    }

    #[inline]
    pub fn decls(&self) -> Option<&'a DeclsBuilder<'a, &'a str>> {
        self.decls
    }

    #[inline]
    pub fn refused(&self) -> Option<crate::refused::Refused<'a>> {
        self.refusal.map(|r| r.refused)
    }

    #[inline]
    pub fn refused_by(&self) -> Option<(ExpandNote<'a>, Option<&'a str>)> {
        self.refusal.and_then(|r| r.by)
    }
}

/// Which text of a call did not lex.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Lexed {
    Body,
    Parameters,
    Input,
    /// The path of the attribute or derive the lowering read for an item call: what the call
    /// is found among the item's attributes by.
    Path,
}

/// Why a call's expansion adds nothing, or adds with a fault.
#[derive(Clone, Copy, Debug)]
pub enum ExpandNote<'a> {
    /// The fill asked for a call the lowering does not know.
    UnknownCall,
    /// An item's attributes left no answer for an attribute macro's or a derive's input.
    ItemAttrs { macro_name: &'a str, error: ItemAttrsError<Infallible> },
    /// The attribute or derive the lowering named is not among the item's attributes as
    /// blaze-expand walks them.
    AttrNotFound { name: &'a str },
    /// No definition of the macro is held (a procedural macro's, or one not read).
    NoDefinition { shape: CallShape, name: &'a str },
    Lex { macro_name: &'a str, what: Lexed, error: LexError },
    /// A builtin blaze-expand has no form of.
    BuiltinUnknown { name: &'a str },
    /// A builtin attribute or derive called function-like.
    BuiltinOtherCalled { shape: CallShape, macro_name: &'a str },
    /// An eager builtin whose arguments hold a call ([`EagerDriver`]) that cannot be expanded
    /// first: the nested call's path as written, and why.
    Eager { macro_name: &'a str, nested: &'a str, why: EagerRefusal },
    Expand { macro_name: &'a str, error: ExpandError },
    /// A diagnostic of the macro's that is no error (a proc macro's warning, note or help): its
    /// expansion is kept.
    Diagnostic { macro_name: &'a str, diagnostic: Diagnostic },
    /// The call FAILED: its expansion holds an error ([`Diagnostic::is_error`]: no rule matched,
    /// `compile_error!`, a proc macro's error). It writes nothing and is stored refused
    /// ([`crate::refused`]), so a name looked up behind it answers `Why::Refused` with this
    /// call's key, which [`crate::failed_call::FailedCall::of`] joins to this note. `path` is the
    /// macro as written (`::std::main` for the implicit call of D104: `implicit`), `failed` the
    /// expansion's own reason with its words.
    Failed { path: &'a str, implicit: bool, failed: blaze_expand::Failed<'a> },
    /// The expansion does not read as items: the outline's first syntax error.
    NotItems { macro_name: &'a str, message: &'a str },
    /// The expansion writes a single macro definition mixing `$crate` tokens from two different
    /// crates ([`crate::crate_roots::ForeignDollarCrate`]).
    ForeignDollarCrate { macro_name: &'a str, krate: CrateItemKey },
    /// The expansion writes another crate's root and keeps no marks to tell it by
    /// ([`crate::crate_roots::RootsLost`]).
    RootsLost { macro_name: &'a str, lost: crate::crate_roots::RootsLost },
    /// A call written in an expansion whose input is no range of that expansion's tokens
    /// ([`crate::nested_input`]): refused, never lexed from the rendered text.
    NestedInput { macro_name: &'a str, error: crate::nested_input::NestedInputError },
    /// A proc macro the host refused to run, and why ([`SourceTexts::proc_macro_unusable`]): its
    /// crate's module cannot run it, or its run stopped; the runner's own words in place of the
    /// expander's bare `HostError`.
    ProcModule { macro_name: &'a str, why: ProcUnusable<'a> },
}

/// Why the host refused a proc macro's run ([`ExpandNote::ProcModule`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ProcUnusable<'a> {
    /// No runner knows the crate: it has no runner key ([`SourceTexts::proc_macro_key`]), so
    /// its macros have no definition to run.
    NoRunner,
    /// The runner's words: which crate, and why its module cannot run the macro (not in the
    /// store under the key asked, does not load, exports no such macro).
    Module(&'a str),
    /// The module ran the macro and the run stopped: the runner's words naming what stopped it
    /// as the macro saw it (its sandbox refusing a path, by the path from the tree it is
    /// served; a limit; a variable this build does not know; a failure). Rule 19.
    Run(&'a str),
}

/// Why a call nested in an eager builtin's input is not expanded.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum EagerRefusal {
    /// Its path names no library builtin (only the builtins are expanded first here).
    NotBuiltin,
    /// It names a library builtin, but the crate defines a macro of that name too.
    Shadowed,
    /// A `macro_rules!` or `macro` definition, not a call.
    NotACall,
    /// The crate or eager expansion limit was reached.
    TooDeep,
    /// The builtin asked for its nested calls again after it was given their answers.
    AskedAgain,
    /// Its arguments could not be copied out of the input.
    Stream,
}

/// How deep calls nest inside eager builtins' inputs before the expansion is refused.
pub const EAGER_DEPTH: usize = 8;

/// Depth available to an eager input after its enclosing expansions.
pub(crate) fn eager_limit(recursion_limit: u32, enclosing: u32) -> usize {
    EAGER_DEPTH.min(u32_to_usize(recursion_limit.saturating_sub(enclosing)))
}

/// Why a module a macro wrote is not made.
#[derive(Clone, Copy, Debug)]
pub enum MadeNote<'a> {
    /// More than [`MAX_MADE_MODULES`] in the crate, a nested module or block
    /// past its depth limit, or a block whose offsets cannot fit in u32.
    TooMany,
    /// Its parent module has no place (no directory to find its file in).
    NoPlace,
    FileNotFound { path: &'a str },
    /// Multiple conflicting `.bl`/`.rs` files exist for a macro-generated `mod x;`.
    AmbiguousFiles { first: &'a str, second: &'a str },
    /// Its file's `#![cfg]` is off.
    CfgOff,
}

/// What a crate's resolution could not read or do: typed, each naming its item. The walk's
/// own notes are [`Tree::notes`].
#[derive(Clone, Debug)]
pub enum NamesNote<'a> {
    Lower(LowerNote<'a>),
    Root(RootNote<'a, 'a>),
    /// A `#[prelude_import]` in a module other than the root.
    PreludeImportOutsideRoot { module: ItemKey },
    /// A module's `ModuleDecls` record that was not written or does not read back: the
    /// module has no record, and a read of it is a task's failure.
    DeclsRecord { module: ItemKey, error: RecordError },
    Expand { call: ItemKey, at: Option<Loc>, note: ExpandNote<'a> },
    Made { name: &'a str, at: Loc, note: MadeNote<'a> },
    /// The crate `krate`'s extern prelude lacks `name`, which the rule gives it
    /// ([`CrateGraph::externs`]): its paths through `name` resolve to nothing.
    ExternDropped { krate: &'a str, name: &'static str, why: ExternGone },
}

/// Why a record is not held.
#[derive(Clone, Debug)]
pub enum RecordError {
    Refused(BuildError),
    NotRead(FormatError),
}

/// Why no names at all.
#[derive(Clone, Debug)]
pub enum NamesError<'a> {
    Graph(GraphError<'a, &'a str>),
    /// Distinct crates would share the first eight bytes used to route item keys.
    CratePrefix { first: CrateItemKey, second: CrateItemKey },
    /// A dependency index past the inputs.
    NoSuchDep { krate: &'a str, name: &'a str, index: usize },
    RootNotRead { krate: &'a str, path: &'a str },
    /// A file of `krate` (its root, or one a `mod` names) could not be read: neither its text
    /// nor its absence is known ([`Found::Unknown`]), so no names are made from a guess.
    SourceUnread { krate: &'a str, error: Unread<'a> },
    /// Invalid or conflicting paths in the crate's source inventory.
    DirModules { krate: &'a str, error: blaze_surface::DirModuleError<'a> },
    /// Reachability depends on a cycle of implicit file claims.
    ClaimCycle { krate: &'a str },
    /// The walk kept finding files or changing claims past [`MOST_WALKS`] passes.
    WalkUnbounded { krate: &'a str },
    OutlineWorker { krate: &'a str, path: &'a str, why: &'a str },
    OutlineCount { krate: &'a str, files: usize, outlines: usize },
    RootRecord { krate: &'a str, error: RecordError },
    /// A crate the graph's waves never reached.
    NotResolved { krate: &'a str },
    /// `krate`'s root names the crate `dep` as `name` (its extern prelude, or what an `extern
    /// crate` may name), and `dep` is not finished: every crate is resolved after the crates it
    /// names (the graph's order, a per-crate call's records), so this is a caller's broken
    /// promise, refused rather than leaving `name` out of the root.
    DepNotFinished { krate: &'a str, name: &'a str, dep: &'a str },
    /// The cell core, the names records' writer, refused the crate.
    Cells { krate: &'a str, error: crate::cells::Unwritten },
    /// The module tree record was not written.
    TreeRecord { krate: &'a str, error: crate::tree_record::TreeRecordError },
    /// The crate root's `#![recursion_limit]` attribute is malformed (not an unsigned decimal
    /// integer string literal).
    InvalidRecursionLimit { krate: &'a str, attr: &'a str },
    /// A registered proc-macro crate's compiled module was missing or unreadable, so its
    /// exports could not be read (rule 3: never fall back silently to parsing source text).
    ProcExports { krate: &'a str, why: &'a str },
    /// Two items' keys begin with the same 16 bytes (a checker key's, front2 keys.rs
    /// `checker_of`), so [`Names::key_beginning`] could not say which one a checker key names
    /// (rule 21: two values under one key is a refusal; the fix is the key). `first` and
    /// `second` in key order, and of all such pairs the least, so the error is the same in any
    /// order of the crates' maps.
    KeyBeginning { first: ItemKey, second: ItemKey },
}

impl fmt::Display for NamesError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            NamesError::Graph(error) => write!(f, "the crate graph: {error}"),
            NamesError::CratePrefix { first, second } => {
                write!(f, "crate keys {first:x} and {second:x} share the same eight-byte item prefix")
            }
            NamesError::NoSuchDep { krate, name, index } => {
                write!(f, "crate `{krate}`: dependency `{name}` is crate {index}, past the inputs")
            }
            NamesError::RootNotRead { krate, path } => write!(f, "crate `{krate}`: its root file {path} is not read"),
            NamesError::SourceUnread { krate, error } => write!(f, "crate `{krate}`: {error} (D193 point 5: an unread file is no absent one)"),
            NamesError::DirModules { krate, error } => write!(f, "crate `{krate}`: directory modules: {error:?}"),
            NamesError::ClaimCycle { krate } => write!(f, "crate `{krate}`: cyclic directory module path claims"),
            NamesError::WalkUnbounded { krate } => {
                write!(f, "crate `{krate}`: the module walk did not stabilize in {MOST_WALKS} passes")
            }
            NamesError::OutlineWorker { krate, path, why } => write!(f, "crate `{krate}`: outlining `{path}`: {why}"),
            NamesError::OutlineCount { krate, files, outlines } => write!(f, "crate `{krate}`: {files} module files yielded {outlines} outlines"),
            NamesError::RootRecord { krate, error } => write!(f, "crate `{krate}`: its CrateRoot record: {error:?}"),
            NamesError::NotResolved { krate } => write!(f, "crate `{krate}`: not reached by the graph's waves"),
            NamesError::DepNotFinished { krate, name, dep } => {
                write!(f, "crate `{krate}`: its dependency `{name}` (crate `{dep}`) is not finished before it")
            }
            NamesError::Cells { krate, error } => write!(f, "crate `{krate}`: {error}"),
            NamesError::TreeRecord { krate, error } => write!(f, "crate `{krate}`: its module tree record: {error:?}"),
            NamesError::InvalidRecursionLimit { krate, attr } => {
                write!(f, "crate `{krate}`: malformed `#![{attr}]`: recursion limit must be an unsigned integer string literal")
            }
            NamesError::ProcExports { krate, why } => {
                write!(f, "crate `{krate}`: its proc-macro module exports could not be read: {why}")
            }
            NamesError::KeyBeginning { first, second } => {
                write!(f, "items {first:?} and {second:?}: their keys begin with the same 16 bytes, so a checker key cannot name one (rule 21, keys-cover-every-input)")
            }
        }
    }
}

/// A module's suffix of a leaf-to-root path, shared by the whole solve.
#[derive(Debug)]
pub struct ModuleChain<'a>(&'a [ItemKey]);

impl<'a> ModuleChain<'a> {
    pub fn as_slice(&self) -> &'a [ItemKey] {
        self.0
    }
}

impl core::ops::Deref for ModuleChain<'_> {
    type Target = [ItemKey];

    fn deref(&self) -> &Self::Target {
        self.0
    }
}

/// Each key has one parent. Only construction can assign chains, so the
/// record writer may reuse any suffix starting with the requested key.
#[derive(Debug)]
pub struct ModuleChains<'a>(HashMap<ItemKey, ModuleChain<'a>, Alloc<'a>>);

impl<'a> core::ops::Deref for ModuleChains<'a> {
    type Target = HashMap<ItemKey, ModuleChain<'a>, Alloc<'a>>;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

/// Visit a map in key order before emitting rows or selecting the first error.
pub(crate) fn by_item_key<'s, 'b, V>(
    map: &'s HashMap<ItemKey, V, Alloc<'_>>,
    alloc: Alloc<'b>,
) -> GuardedVec<'b, (&'s ItemKey, &'s V)> {
    let mut rows = GuardedVec::<(&ItemKey, &V)>::with_capacity_in(map.len(), alloc);
    for row in map.iter() {
        rows.push(row);
    }
    rows.sort_unstable_by_key(|&(key, _)| *key);
    rows
}

fn module_chains<'a, 'r>(
    modules: impl Iterator<Item = (ItemKey, Option<ItemKey>)>,
    outside: impl Fn(ItemKey) -> Option<&'r [ItemKey]>,
    bump: Bump<'a>,
) -> Result<ModuleChains<'a>, crate::cells::Unwritten> {
    let alloc = bump.alloc();
    let invalid = |module, method| crate::cells::Unwritten::Load(crate::cells::CellError::Facts {
        module,
        error: SurfaceError::NotBuilt(blaze_surface::NotBuilt { method, item: module }),
    });
    let mut parents = HashMap::with_capacity_in(modules.size_hint().0, alloc);
    let mut non_leaves = GuardedVec::with_capacity_in(modules.size_hint().0, alloc);
    let mut duplicate = None;
    for (key, parent) in modules {
        if parents.insert(key, (parent, true)).is_some() {
            duplicate = Some(duplicate.map_or(key, |old: ItemKey| old.min(key)));
        }
        if let Some(p) = parent {
            non_leaves.push(p);
        }
    }
    if let Some(key) = duplicate {
        return Err(invalid(key, "duplicate module in ancestry"));
    }
    let mut chains: HashMap<ItemKey, ModuleChain<'a>, Alloc<'a>> = HashMap::with_capacity_in(parents.len(), alloc);
    let mut path = GuardedVec::new_in(alloc);
    // Each leaf must have a contiguous slice. Write no other paths.
    for p in non_leaves {
        if let Some(entry) = parents.get_mut(&p) {
            entry.1 = false;
        }
    }
    for (&leaf, &(_, is_leaf)) in by_item_key(&parents, alloc) {
        if !is_leaf {
            continue;
        }
        path.clear();
        let mut at = Some(leaf);
        while let Some(key) = at {
            if chains.contains_key(&key) {
                break;
            }
            let Some(&(parent, _)) = parents.get(&key) else { break };
            if path.len() == parents.len() {
                return Err(invalid(key, "cyclic module ancestry"));
            }
            path.push(key);
            at = parent;
        }
        let local = path.len();
        if let Some(key) = at {
            // A contiguous leaf needs a copy of this suffix, but no more parent reads.
            match chains.get(&key) {
                Some(chain) => path.extend_from_slice(chain.as_slice()),
                None => path.extend_from_slice(outside(key).ok_or_else(|| invalid(key, "missing outer module chain"))?),
            }
        }
        let shared: &'a [ItemKey] = bump.alloc_slice_copy(&path);
        let mut suffix = shared;
        for &key in shared.iter().take(local) {
            chains.insert(key, ModuleChain(suffix));
            let Some((_, rest)) = suffix.split_first() else { return Err(invalid(key, "missing chain suffix")) };
            suffix = rest;
        }
    }
    if chains.len() != parents.len() {
        if let Some(&key) = parents.keys().filter(|key| !chains.contains_key(*key)).min() {
            return Err(invalid(key, "module ancestry has no leaf"));
        }
    }
    Ok(ModuleChains(chains))
}

/// One crate's names, and everything made on the way.
#[derive(Debug)]
pub struct CrateNames<'a> {
    pub name: &'a str,
    pub key: CrateItemKey,
    library_keys: [Option<CrateItemKey>; 4],
    pub edition: Edition,
    pub implicit: Implicit,
    /// For a proc-macro crate, the key its proc-macro runner knows it by
    /// ([`SourceTexts::proc_macro_key`]); `None` for any other crate, or one no runner has.
    pub proc_key: Option<CrateItemKey>,
    pub cfg: Cfg<'a, 'a>,
    /// Its root file's own `#![no_std]` and `#![no_core]`.
    pub root_attrs: RootAttrs,
    /// Original graph edges, before root declarations introduce aliases. The flag
    /// marks membership in the extern prelude. A partial solve may lack this proof.
    #[cfg(feature = "records")]
    pub(crate) code_externs: Option<GuardedVec<'a, (&'a str, CrateItemKey, bool)>>,
    /// Every file read, by index (a [`Loc`]'s and an [`At::File`]'s).
    pub files: GuardedVec<'a, &'a SourceFile<'a>>,
    pub tree: Tree<'a, 'a>,
    /// The module tree record ([`crate::tree_record`]): what a one-group solve of this crate
    /// reads instead of walking and lowering every file.
    pub tree_record: &'a [u8],
    /// The root module.
    pub root: ItemKey,
    /// Each walked module's place and declarations, read back from its record.
    pub decls: HashMap<ItemKey, (ModuleInfo<&'a str>, Guarded<'a, DeclsBuilder<'a, &'a str>>), Alloc<'a>>,
    /// The `CrateRoot` record, read back.
    pub crate_root: Guarded<'a, CrateRootBuilder<'a, &'a str>>,
    /// Each module's chain up to the root, itself first (walked and made).
    pub chains: ModuleChains<'a>,
    pub tables: Tables<'a>,
    pub made: HashMap<ItemKey, MadeModule<'a>, Alloc<'a>>,
    pub expansions: HashMap<ItemKey, Expansion<'a>, Alloc<'a>>,
    /// Each module's finished scope.
    pub done: HashMap<ItemKey, Resolved<'a, &'a str>, Alloc<'a>>,
    /// The written modules by group (E4, cells/groups.rs): one record per strongly connected
    /// component of their reads, sorted by first member. Empty unless the caller asked
    /// ([`crate::task::Par::names_groups`]).
    pub groups: GuardedVec<'a, crate::NameGroup<'a>>,
    pub notes: GuardedVec<'a, NamesNote<'a>>,
    /// D189 step 4 (`BlockScopes::Bodies`): the bodies that may write an item in a block, held
    /// for their own solve ([`crate::body_scope`]), by key. Empty under `Modules`, where their
    /// blocks are modules of the crate.
    pub bodies: GuardedVec<'a, HeldBody<'a>>,
    /// Each `link_name`/`export_name` value written as a macro call, expanded at its item's
    /// place: one row per item and attribute, sorted ([`crate::attr_values::row`] reads one).
    pub values: GuardedVec<'a, crate::attr_values::ValueRow<'a>>,
    /// Ordered `#[proc_macro*]` exports of a proc-macro crate (direct + macro-expanded),
    /// matching the exact entry order of the synthesized `_DECLS` static.
    pub proc_exports: GuardedVec<'a, crate::task::ProcHarnessEntry<'a>>,
    /// Sorted, deduplicated foreign crate prefixes (`[u8; 8]`) semantically resolved during this
    /// crate's name resolution and macro expansion.
    pub used_dep_prefixes: GuardedVec<'a, [u8; 8]>,
}

/// A body whose blocks a crate solve left to the body's own solve (D189 step 4).
#[derive(Clone, Copy, Debug)]
pub struct HeldBody<'a> {
    pub src: crate::task::BodySrc<'a>,
    /// The expansion that wrote the body (its origins), `None` for a file's.
    pub writer: Option<HeldBodyWriter<'a>>,
    /// The length of the body's module's textual sequence at the body's place (cells/body.rs
    /// `textual_cuts`): what a `macro_rules!` walk out of its blocks reads of the module.
    /// `None`: the crate solve did not read that place (a walk out of the body is refused).
    pub cut: Option<u32>,
}

/// A writing expansion and the exact call that produced it.
#[derive(Clone, Copy, Debug)]
pub struct HeldBodyWriter<'a> {
    pub call: ItemKey,
    pub made: &'a ExpansionText<'a>,
}

impl<'a> CrateNames<'a> {
    /// The file and 1-based line of `loc`.
    pub fn line_of(&self, loc: Loc) -> Option<(&'a SourceFile<'a>, usize)> {
        let file = *self.files.get(u32_to_usize(loc.file))?;
        let line = file.text.as_bytes().iter().take(u32_to_usize(loc.offset)).filter(|it| **it == b'\n').count() + 1;
        Some((file, line))
    }

    /// The text `at` is, and its outline.
    pub fn outline_at(&self, at: At) -> Option<(&'a str, &'a Outline<'a>)> {
        match at {
            At::File(file) => self.files.get(u32_to_usize(file)).map(|f| (f.text, &f.outline)),
            At::Expansion(call) => self.expansions.get(&call).and_then(|e| e.made).map(|m| (m.text, &m.outline)),
        }
    }

    /// The extern block declaring an item, including one emitted by a macro call in the block.
    /// ABI and link attributes are properties of the same block.
    pub(crate) fn foreign_block_site(&self, mut at: At, mut idx: ItemIndex) -> Result<Option<(At, ItemIndex)>, &'static str> {
        // Bounded by expansion count + 1 so even a malformed cycle cannot loop forever (rule 18).
        for _ in 0..=self.expansions.len() {
            let (_, outline) = self.outline_at(at).ok_or("missing enclosing declaration outline")?;
            let entry = usize::try_from(idx.0)
                .ok()
                .and_then(|i| outline.items().get(i))
                .ok_or("missing enclosing declaration outline")?;
            if let Some(parent) = entry.parent {
                return Ok(matches!(outline.item(parent).detail, blaze_surface::ItemDetail::ExternBlock { .. }).then_some((at, parent)));
            }
            let At::Expansion(call) = at else {
                return Ok(None);
            };
            let Some(place) = self.tables.calls.get(&call).and_then(|src| src.place) else {
                return Ok(None);
            };
            let Some(parent_at) = place.text else {
                return Ok(None);
            };
            at = parent_at;
            idx = place.item;
        }
        Ok(None)
    }

    /// The module path of `module` (`krate::a::b`), walked or made.
    pub fn path_of(&self, module: ItemKey) -> Option<&str> {
        if let Some(&i) = self.tree.by_key.get(&module) {
            return Some(self.tree.modules.get(i)?.path.as_str());
        }
        self.made.get(&module).map(|m| m.path)
    }

    /// The path of the module whose own text declares enum `key`, among the modules this solve
    /// lowered (a refusal naming an enum prints where it is: rule 19).
    pub fn enum_path_of(&self, key: ItemKey) -> Option<&str> {
        let module = self.decls.iter().filter_map(|(&module, (_, d))| {
            d.0.items.iter().any(|it| it.def.key == key && it.def.kind == DefKind::Enum).then_some(module)
        }).min()?;
        self.path_of(module)
    }

    /// A module's place, walked or made.
    pub(crate) fn info(&self, module: ItemKey) -> Option<ModuleInfo<&'a str>> {
        self.decls.get(&module).map(|it| it.0).or_else(|| self.made.get(&module).map(|m| m.info))
    }

    /// Whether `module` is a block's module ([`ModuleOrigin::AnonBlock`]).
    pub(crate) fn anonymous(&self, module: ItemKey) -> bool {
        self.made.get(&module).map_or(false, |m| m.origin.is_block())
    }
}

/// A module of a crate, walked or written by a macro.
#[derive(Clone, Copy, Debug)]
pub struct ModuleAt<'r> {
    pub origin: ModuleOrigin,
    pub key: ItemKey,
    pub parent: Option<ItemKey>,
    pub path: &'r str,
    /// The text its items are in, and its own item there (`None`: the whole file).
    pub at: At,
    pub item: Option<ItemIndex>,
}

/// The names of every crate of a graph.
#[derive(Debug)]
pub struct Names<'a> {
    graph: CrateGraph<'a, &'a str>,
    /// By [`CrateId`].
    crates: GuardedVec<'a, &'a CrateNames<'a>>,
    /// The same, as the resolution held them while it ran (every one `Some`): what a lookup
    /// reads.
    slots: GuardedVec<'a, Option<Dep<'a>>>,
    by_prefix: HashMap<[u8; 8], usize, Alloc<'a>>,
    /// Each item with text, by its key's first 16 bytes (a checker key's: front2 keys.rs
    /// `checker_of`); two keys beginning alike refuse the names at construction
    /// ([`NamesError::KeyBeginning`]). What [`Names::key_beginning`] answers, so a reader
    /// holding a checker key finds the item's own facts (its declared lifetimes, D155) without
    /// a map filed in a fixed order.
    by_beginning: HashMap<[u8; 16], ItemKey, Alloc<'a>>,
    alloc: Alloc<'a>,
}

/// [`Names::by_beginning`] over every crate's items, or the least pair of items whose keys
/// begin alike (rule 21). Every clash is seen before one is reported, so which pair is named
/// does not depend on the maps' order (rule 25).
fn beginnings<'a>(all: &[&'a CrateNames<'a>], alloc: Alloc<'a>) -> Result<HashMap<[u8; 16], ItemKey, Alloc<'a>>, NamesError<'a>> {
    index_beginnings(all.iter().flat_map(|c| c.tables.texts.keys().copied()), alloc)
}

fn index_beginnings<'a>(keys: impl Iterator<Item = ItemKey>, alloc: Alloc<'a>) -> Result<HashMap<[u8; 16], ItemKey, Alloc<'a>>, NamesError<'a>> {
    let mut by: HashMap<[u8; 16], ItemKey, Alloc<'a>> = HashMap::new_in(alloc);
    let mut clash: Option<(ItemKey, ItemKey)> = None;
    for key in keys {
        let mut first = [0u8; 16];
        first.copy_from_slice(&key.0.0[..16]);
        match by.get(&first) {
            Some(&held) if held != key => {
                let pair = if held < key { (held, key) } else { (key, held) };
                // Keep the least prefix representative for a third or later collision.
                if key < held {
                    by.insert(first, key);
                }
                if clash.map_or(true, |least| pair < least) {
                    clash = Some(pair);
                }
            }
            Some(_) => {}
            None => {
                by.insert(first, key);
            }
        }
    }
    match clash {
        Some((first, second)) => Err(NamesError::KeyBeginning { first, second }),
        None => Ok(by),
    }
}

#[cfg(test)]
#[test]
fn prefix_collision_reports_the_two_least_distinct_keys() {
    let key = |tail| {
        let mut bytes = [0; 32];
        bytes[31] = tail;
        ItemKey(ContentId(bytes))
    };
    let (a, b, c) = (key(1), key(2), key(3));
    let alloc = blaze_own::testing::heap().alloc();
    for keys in [[c, a, b], [b, c, a], [a, c, b]] {
        assert!(matches!(index_beginnings(keys.into_iter(), alloc),
            Err(NamesError::KeyBeginning { first, second }) if (first, second) == (a, b)));
    }
}

impl<'a> Names<'a> {
    /// The item whose key begins with `first` (a checker key's 16 bytes), or `None` when no
    /// item with text does. Never ambiguous: two keys beginning alike refused the names when
    /// they were made ([`NamesError::KeyBeginning`]).
    pub fn key_beginning(&self, first: [u8; 16]) -> Option<ItemKey> {
        self.by_beginning.get(&first).copied()
    }

    /// The crates of `crates` resolved one by one (`crate_scope::resolve_by_records`, `all` by
    /// crate index), read as one set: lookups go through each crate's own names.
    pub fn of_crates(crates: &[CrateInput<'a>], sysroot: Sysroot, all: &[&'a CrateNames<'a>], alloc: Alloc<'a>) -> Result<Names<'a>, NamesError<'a>> {
        let graph = graph_of(crates, sysroot, alloc)?;
        let by_prefix = crate_slots(all.len(), |i| all[i].key, alloc)?;
        let mut slots = GuardedVec::with_capacity_in(all.len(), alloc);
        for c in all {
            slots.push(Some(Dep::Whole(*c)));
        }
        let by_beginning = beginnings(all, alloc)?;
        Ok(Names { graph, crates: GuardedVec::from_slice_in(all, alloc), slots, by_prefix, by_beginning, alloc })
    }

    pub fn graph(&self) -> &CrateGraph<'a, &'a str> {
        &self.graph
    }

    /// The allocator these names were made in: a walk's held scratch is made in it, so it
    /// lives as long as the names it reads (blaze-ladder front2/source.rs).
    pub fn alloc(&self) -> Alloc<'a> {
        self.alloc
    }

    /// Every crate, by [`CrateId`] (its index in the inputs).
    pub fn crates(&self) -> &[&'a CrateNames<'a>] {
        &self.crates
    }

    pub fn try_krate(&self, krate: usize) -> Option<&'a CrateNames<'a>> {
        self.crates.get(krate).copied()
    }

    pub fn try_edition(&self, krate: usize) -> Option<Edition> {
        self.try_krate(krate).map(|c| c.edition)
    }

    pub fn try_root(&self, krate: usize) -> Option<ItemKey> {
        self.try_krate(krate).map(|c| c.root)
    }

    /// Requires a crate index from this graph. For untrusted indices use [`Names::try_krate`].
    pub fn krate(&self, krate: usize) -> &'a CrateNames<'a> {
        self.crates[krate]
    }

    /// The crate `key` (a module, item, macro or variant) is of.
    pub fn crate_of(&self, key: ItemKey) -> Option<usize> {
        self.by_prefix.get(&prefix(key)).copied()
    }

    pub fn edition(&self, krate: usize) -> Edition {
        self.krate(krate).edition
    }

    /// The crate's root module.
    pub fn root(&self, krate: usize) -> ItemKey {
        self.krate(krate).root
    }

    /// The module an item is declared in (items with text: of files and of expansions).
    pub fn module_of(&self, item: ItemKey) -> Option<ItemKey> {
        self.item_text(item).map(|t| t.module)
    }

    pub fn item_text(&self, item: ItemKey) -> Option<&ItemText<'a>> {
        self.crates.get(self.crate_of(item)?)?.tables.texts.get(&item).map(|it| &it.0)
    }

    /// The item at entry `item` of the text `at` of `krate` (a file, or a call's expansion):
    /// [`Names::place`] the other way.
    pub fn key_at(&self, krate: usize, at: At, item: ItemIndex) -> Option<ItemKey> {
        self.crates.get(krate)?.tables.by_place.get(&(at, item)).copied()
    }

    pub fn place(&self, item: ItemKey) -> Option<Place> {
        let krate = self.crate_of(item)?;
        let (text, at) = self.crates.get(krate)?.tables.texts.get(&item)?;
        Some(Place { krate, at: *at, item: text.item })
    }

    /// The text rows of `krate` in key order, including each item's source location.
    pub fn item_rows(&self, krate: usize) -> GuardedVec<'a, (&ItemKey, &(ItemText<'a>, At))> {
        match self.crates.get(krate) {
            Some(c) => by_item_key(&c.tables.texts, self.alloc),
            None => GuardedVec::<(&ItemKey, &(ItemText<'a>, At))>::new_in(self.alloc),
        }
    }

    /// Every item with text of `krate` in key order: its key, its module, its place.
    pub fn items(&self, krate: usize) -> impl Iterator<Item = (ItemKey, ItemKey, Place)> + '_ {
        self.item_rows(krate).into_iter()
            .map(move |(&key, (text, at))| (key, text.module, Place { krate, at: *at, item: text.item }))
    }

    /// Every module of `krate`: the walked ones in walk order, then those macros wrote in key order.
    pub fn modules(&self, krate: usize) -> impl Iterator<Item = ModuleAt<'_>> + '_ {
        self.crates.get(krate).into_iter().flat_map(move |&c| {
            let walked = c.tree.modules.iter().map(move |m| ModuleAt {
                origin: ModuleOrigin::Named,
                key: m.key,
                parent: m.parent.and_then(|p| c.tree.modules.get(p)).map(|parent| parent.key),
                path: m.path.as_str(),
                at: At::File(m.file),
                item: m.item,
            });
            let made = by_item_key(&c.made, self.alloc).into_iter().map(|(&key, m)| ModuleAt {
                origin: m.origin, key, parent: m.info.parent, path: m.path, at: m.at, item: m.item,
            });
            walked.chain(made)
        })
    }

    pub fn macro_src(&self, def: ItemKey) -> Option<MacroSrc<'a>> {
        self.crates.get(self.crate_of(def)?)?.tables.macros.get(&def).copied()
    }

    /// A file's outline, made once by the resolution.
    pub fn outline(&self, krate: usize, file: u32) -> Option<&'a Outline<'a>> {
        self.crates.get(krate)?.files.get(u32_to_usize(file)).map(|f| &f.outline)
    }

    /// The text `at` is in `krate`, and its outline.
    pub fn outline_at(&self, krate: usize, at: At) -> Option<(&'a str, &'a Outline<'a>)> {
        self.crates.get(krate)?.outline_at(at)
    }

    pub fn notes(&self, krate: usize) -> &[NamesNote<'a>] {
        self.crates.get(krate).map(|c| c.notes.as_slice()).unwrap_or(&[])
    }

    /// Read a module or enum's own binding, then its glob edges. A completed miss is
    /// `Ok(None)`. An unread or incomplete walk cannot prove absence.
    pub fn try_lookup(&self, module: ItemKey, ns: Namespace, name: &'a str) -> Result<Option<Binding>, PathError> {
        Built { crates: &self.slots, by_prefix: &self.by_prefix, asked: None }
            .lookup(module, ns, name, self.alloc)
            .map_err(|error| PathError { module, at: 0, why: error.why(module) })
    }

    /// [`crate::names::path`] with segments of any lifetime (a lowered body's view, an
    /// expansion's text): the records are read as of the segments' shorter borrow.
    pub fn path(&self, module: ItemKey, ns: Namespace, written: Written<'_, &str>, alloc: Alloc<'_>) -> Result<crate::names::Resolved, PathError> {
        crate::names::path(self.shorter(), module, ns, written, alloc)
    }

    /// [`crate::names::traits_in_scope`] over these names.
    pub fn traits_in_scope<'b>(&self, module: ItemKey, alloc: Alloc<'b>) -> Result<GuardedVec<'b, ItemKey>, PathError> {
        crate::names::traits_in_scope::<&'a str, _>(self, module, alloc)
    }

    /// [`crate::names::traits_exported_for`] over these names.
    pub fn traits_exported_for<'b>(&self, target: ItemKey, caller: ItemKey, alloc: Alloc<'b>) -> Result<GuardedVec<'b, ItemKey>, PathError> {
        crate::names::traits_exported_for::<&'a str, _>(self, target, caller, alloc)
    }

    /// A trait's or an impl's members on under its crate's cfg, in declaration order; `None`
    /// when `owner` is no trait or impl held.
    pub fn members(&self, owner: ItemKey) -> Option<&[Member<'a>]> {
        self.crates.get(self.crate_of(owner)?)?.tables.members.get(&owner).map(|m| m.as_slice())
    }

    /// The constructor of a tuple or unit struct: the struct's own key, which its value-namespace
    /// binding names; `None` for a struct with named fields or anything else.
    pub fn ctor(&self, strukt: ItemKey) -> Option<ItemKey> {
        self.crates.get(self.crate_of(strukt)?)?.tables.ctors.contains_key(&strukt).then_some(strukt)
    }

    /// An enum's variants on under its crate's cfg, in declaration order.
    pub fn variants(&self, owner: ItemKey) -> Option<&[Variant<&'a str>]> {
        self.crates.get(self.crate_of(owner)?)?.tables.enums.get(&owner).map(|v| v.as_slice())
    }

    /// These names, read under a shorter lifetime: every name a record holds outlives it.
    fn shorter<'s>(&'s self) -> &'s Names<'s> {
        self
    }

    /// The item a whole path written in `module` names in `ns`, in whichever crate defines it:
    /// a body's macro call or a derive's name (`Namespace::Macros`), a type, a fn. `module` is
    /// the module the path is written in (for a path in a body, the body's enclosing module,
    /// [`Names::module_of`]); a `macro_rules!` written earlier in the same body is the caller's
    /// to try first. A path whose prefix names something with no names under it (`Type::new`)
    /// is [`Why::NotAModule`] at the first segment not consumed: the type checker's, not this.
    /// `alloc` is scratch for the walk; nothing is kept in it.
    pub fn item_at(&self, module: ItemKey, ns: Namespace, written: Written<'_, &str>, alloc: Alloc<'_>) -> Result<ItemAt<'a>, PathError> {
        let found = self.path(module, ns, written, alloc)?;
        self.resolved_item(module, ns, written.segments.len(), found)
    }

    /// A call at a held body's place, before any later textual definitions.
    pub fn macro_at_cut(&self, module: ItemKey, written: Written<'_, &str>, cut: Option<u32>, alloc: Alloc<'_>) -> Result<ItemAt<'a>, PathError> {
        let found = crate::names::body_macro_path(self.shorter(), module, cut, written, alloc)?;
        self.resolved_item(module, Namespace::Macros, written.segments.len(), found)
    }

    fn resolved_item(&self, module: ItemKey, ns: Namespace, len: usize, found: crate::names::Resolved) -> Result<ItemAt<'a>, PathError> {
        let def = found.whole(len).ok_or(PathError { module, at: found.consumed, why: Why::NotAModule })?;
        let krate = self.crate_of(def.key).ok_or(PathError { module, at: len.saturating_sub(1), why: Why::NotRead { module: def.key, layer: Unheld::Step } })?;
        let macro_src = match ns {
            Namespace::Macros => self.macro_src(def.key),
            Namespace::Types | Namespace::Values => None,
        };
        Ok(ItemAt { krate, def, macro_src })
    }
}

impl<'a> Names<'a> {
    // Names::of_crates may assemble earlier solves under a new sysroot.
    fn library_keys(&self) -> [Option<CrateItemKey>; 4] {
        let root = self.graph.sysroot();
        root.macro_libraries().map(|slot| slot.and_then(|id| self.crates.get(id.index()).map(|owner| owner.key)))
    }

    /// Only the graph's sysroot slots confer trust, never a crate or import name.
    pub fn allows_library_macros(&self, krate: CrateItemKey) -> bool {
        self.library_keys().contains(&Some(krate))
    }

    /// The definition the macro path `written` in `module` names, called as `shape`: for a
    /// body's call of a dependency's macro, built where the fill builds its own
    /// ([`definition_of`]), in the defining crate's `$crate` and edition.
    pub fn macro_definition(&self, module: ItemKey, shape: CallShape, written: Written<'_, &str>, alloc: Alloc<'a>) -> Result<MacroDefinition<'a>, MacroDefError<'a>> {
        let found = self.item_at(module, Namespace::Macros, written, alloc)
            .and_then(|item| item.for_call(module, written.segments.len(), shape)).map_err(MacroDefError::Path)?;
        self.definition_at(found, shape, self.caller_edition(module).map_err(MacroDefError::Path)?, alloc)
    }

    pub(crate) fn caller_edition(&self, module: ItemKey) -> Result<Option<edition::BlazeEdition>, PathError> {
        self.crate_of(module).and_then(|i| self.crates.get(i))
            .map(|caller| caller.implicit.std.blaze_edition())
            .ok_or(PathError { module, at: 0, why: Why::NotRead { module, layer: Unheld::Step } })
    }

    pub(crate) fn definition_at(&self, found: ItemAt<'a>, shape: CallShape, caller: Option<edition::BlazeEdition>, alloc: Alloc<'a>) -> Result<MacroDefinition<'a>, MacroDefError<'a>> {
        let Some(src) = found.macro_src else { return Err(MacroDefError::NoSource { def: found.def, krate: found.krate }) };
        let owner = self.crates.get(found.krate).ok_or(MacroDefError::NoSource { def: found.def, krate: found.krate })?;
        let def = definition_of(src, owner.key, owner.proc_key, owner.edition, shape, alloc)
            .map_err(MacroDefError::Refused)?
            .with_library_macro(self.allows_library_macros(owner.key));
        blaze_expand::check_macro_allowed(&def, caller)
            .map_err(|error| MacroDefError::Refused(ExpandNote::Expand { macro_name: src.name, error }))?;
        Ok(def)
    }
}

/// What [`Names::item_at`] found: the defining crate (an index of [`Names::crates`]), the
/// definition, and for a macro its source as lowered (`None` for a builtin or procedural one,
/// whose definition is not a `macro_rules!`/`macro` body).
#[derive(Clone, Copy, Debug)]
pub struct ItemAt<'a> {
    pub krate: usize,
    pub def: Def,
    pub macro_src: Option<MacroSrc<'a>>,
}

impl ItemAt<'_> {
    pub(crate) fn for_call(self, module: ItemKey, len: usize, shape: CallShape) -> Result<Self, PathError> {
        if matches!(self.def.kind, DefKind::Macro(shapes) if shapes.accepts(shape)) {
            return Ok(self);
        }
        Err(PathError { module, at: len.saturating_sub(1), why: Why::NotFound })
    }
}

impl<'a> World<&'a str> for Names<'a> {
    type Scope<'w>
        = &'w ScopeBuilder<'a, &'a str>
    where
        Self: 'w;
    type Root<'w>
        = &'w CrateRootBuilder<'a, &'a str>
    where
        Self: 'w;

    fn scope(&self, module: ItemKey) -> Option<&ScopeBuilder<'a, &'a str>> {
        self.crates.get(self.crate_of(module)?)?.done.get(&module).map(|r| &r.scope.0)
    }

    fn chain(&self, module: ItemKey) -> Option<&[ItemKey]> {
        self.crates.get(self.crate_of(module)?)?.chains.get(&module).map(|c| c.as_slice())
    }

    fn root_of(&self, key: ItemKey) -> Option<&CrateRootBuilder<'a, &'a str>> {
        Some(&self.crates.get(self.crate_of(key)?)?.crate_root.0)
    }

    fn root(&self, krate: CrateItemKey) -> Option<&CrateRootBuilder<'a, &'a str>> {
        let c = self.crates.get(*self.by_prefix.get(&krate.prefix())?)?;
        (c.key == krate).then_some(&c.crate_root.0)
    }

    fn variant(&self, owner: ItemKey, name: &'a str) -> Option<Option<VariantHit>> {
        Some(variant_in(Names::variants(self, owner)?, name))
    }

    fn no_implicit_prelude(&self, module: ItemKey) -> bool {
        let Some(at) = self.crate_of(module) else { return false };
        let Some(c) = self.crates.get(at) else { return false };
        let Some(chain) = c.chains.get(&module) else { return false };
        chain.iter().any(|m| c.info(*m).map_or(false, |info| info.no_implicit_prelude))
    }

    fn anonymous(&self, module: ItemKey) -> bool {
        self.crate_of(module).and_then(|at| self.crates.get(at)).map_or(false, |c| c.anonymous(module))
    }
}

// ---------------------------------------------------------------------------------------------
// The call.

/// The most passes of the module walk: each pass reads the files the last one found named.
pub const MOST_WALKS: usize = 1 << 12;

/// The most modules macros may write in one crate: past it, a module is refused by name.
pub const MAX_MADE_MODULES: usize = 1 << 16;

/// The names of every crate of `crates`, each after its dependencies; `sysroot` says which
/// of them are core, alloc, std and bstd.
pub fn resolve_crates<'a, S: SourceTexts<'a>, P: Par>(
    crates: &[CrateInput<'a>],
    sysroot: Sysroot,
    sources: &S,
    par: &P,
    bump: Bump<'a>,
) -> Result<Names<'a>, NamesError<'a>> {
    let alloc = bump.alloc();
    let graph = graph_of(crates, sysroot, alloc)?;
    let mut finished: GuardedVec<'a, Option<Dep<'a>>> = GuardedVec::with_capacity_in(crates.len(), alloc);
    finished.extend(crates.iter().map(|_| None));
    let mut whole: GuardedVec<'a, Option<&'a CrateNames<'a>>> = GuardedVec::with_capacity_in(crates.len(), alloc);
    whole.extend(crates.iter().map(|_| None));
    let mut by_prefix = HashMap::new_in(alloc);
    let prepares = Prepares::new_in(bump);
    for wave in graph.waves() {
        for &id in wave {
            let Some(input) = crates.get(id.index()) else {
                continue;
            };
            let done = {
                let built = Built { crates: &finished, by_prefix: &by_prefix, asked: None };
                resolve_one::<S, P>(&graph, input, id, id.index(), &built, sources, par, prepares, &crate::expansions::KeptExpansions::none(alloc), bump)?
            };
            let done: &'a CrateNames<'a> = bump.alloc_val(done);
            by_prefix.insert(done.key.prefix(), id.index());
            let Some((slot, names)) = finished.get_mut(id.index()).zip(whole.get_mut(id.index())) else {
                return Err(NamesError::NotResolved { krate: input.name });
            };
            *slot = Some(Dep::Whole(done));
            *names = Some(done);
        }
    }
    let mut all = GuardedVec::with_capacity_in(crates.len(), alloc);
    for (input, c) in crates.iter().zip(whole.iter()) {
        match c {
            Some(c) => all.push(*c),
            None => return Err(NamesError::NotResolved { krate: input.name }),
        }
    }
    let by_beginning = beginnings(&all, alloc)?;
    Ok(Names { graph, crates: all, slots: finished, by_prefix, by_beginning, alloc })
}

/// A prefix may stand in for a full key only after validating the whole set.
/// Aliases of the same crate keep their original last-slot semantics.
pub(crate) fn crate_slots<'a>(
    len: usize,
    key: impl Fn(usize) -> CrateItemKey,
    alloc: Alloc<'a>,
) -> Result<HashMap<[u8; 8], usize, Alloc<'a>>, NamesError<'a>> {
    let mut slots = HashMap::with_capacity_in(len, alloc);
    for at in 0..len {
        let second = key(at);
        if let Some(previous) = slots.insert(second.prefix(), at) {
            let first = key(previous);
            if first != second {
                return Err(NamesError::CratePrefix { first, second });
            }
        }
    }
    Ok(slots)
}

/// The graph of `crates` (each one's `deps` index `crates`) over `sysroot`.
pub(crate) fn graph_of<'a>(crates: &[CrateInput<'a>], sysroot: Sysroot, alloc: Alloc<'a>) -> Result<CrateGraph<'a, &'a str>, NamesError<'a>> {
    crate_slots(crates.len(), |i| crates[i].key, alloc)?;
    let mut graph_crates = GuardedVec::with_capacity_in(crates.len(), alloc);
    for c in crates {
        let mut deps = GuardedVec::with_capacity_in(c.deps.len(), alloc);
        for &(name, index) in c.deps {
            let krate = u32::try_from(index)
                .ok()
                .filter(|_| index < crates.len())
                .ok_or(NamesError::NoSuchDep { krate: c.name, name, index })?;
            deps.push(GraphDep { name, krate: CrateId(krate) });
        }
        graph_crates.push(GraphCrate {
            name: c.name,
            edition: c.edition,
            implicit: c.implicit,
            features: GuardedVec::from_slice_in(c.features, alloc),
            cfg: GuardedVec::from_slice_in(c.cfg, alloc),
            deps,
        });
    }
    CrateGraph::new_in(graph_crates, sysroot, alloc).map_err(NamesError::Graph)
}

// ---------------------------------------------------------------------------------------------
// The crates finished so far.

/// The crates finished before the one resolving, found by the prefix every key of a crate
/// begins with.
pub struct Built<'r, 'a> {
    pub(crate) crates: &'r [Option<Dep<'a>>],
    pub(crate) by_prefix: &'r HashMap<[u8; 8], usize, Alloc<'a>>,
    /// Where each question asked of these crates is noted ([`crate::asked`]): a per-crate
    /// solve's read list; `None` where nothing is kept.
    pub(crate) asked: Option<&'r crate::asked::Asked<'a>>,
}

fn prefix(key: ItemKey) -> [u8; 8] {
    let mut out = [0u8; 8];
    out.copy_from_slice(&key.0.0[..8]);
    out
}

impl<'r, 'a> Built<'r, 'a> {
    fn at(&self, index: usize) -> Option<Dep<'a>> {
        self.crates.get(index).copied().flatten()
    }

    pub(crate) fn of(&self, key: ItemKey) -> Option<Dep<'a>> {
        self.at(*self.by_prefix.get(&prefix(key))?)
    }

    /// Notes a question asked of these crates (no-op where nothing is kept).
    pub(crate) fn ask(&self, question: impl FnOnce() -> crate::asked::Question<'a>) {
        if let Some(asked) = self.asked {
            asked.push(question());
        }
    }

    /// One lookup without a reusable scratch or a read list.
    pub(crate) fn lookup(&self, module: ItemKey, ns: Namespace, name: &'a str, alloc: Alloc<'_>) -> Result<Option<Binding>, DepFailure> {
        self.lookup_tracked_in(module, ns, name, &mut blaze_surface::ThroughScratch::new_in(alloc)).binding()
    }

    /// Like [`Built::lookup`], distinguishing a direct own-binding hit in `module`
    /// ([`DepLookup::Direct`]) from a glob-walked or absent result ([`DepLookup::Walked`]).
    pub(crate) fn lookup_tracked_in(&self, module: ItemKey, ns: Namespace, name: &'a str, scratch: &mut blaze_surface::ThroughScratch<'_>) -> DepLookup {
        struct Records<'q, 'r, 'a> {
            built: &'q Built<'r, 'a>,
            ns: Namespace,
            name: &'a str,
            refused: Option<DepFailure>,
        }
        impl<'a> crate::Sources<'a> for Records<'_, '_, 'a> {
            type Stop = DepFailure;
            fn node(&mut self, source: Def) -> Result<Node<'a>, DepFailure> {
                let unread = DepFailure::NotRead(source.key);
                let other = self.built.of(source.key).ok_or(unread)?;
                let Some(scope) = other.scope(source.key) else {
                    let variants = other.enum_of(source.key).ok_or(unread)?;
                    let found = match variant_answer(variants.iter(), self.ns, self.name) {
                        NameAnswer::Found { def, vis, state, .. } => Some(Passed { def, vis, state }),
                        NameAnswer::Absent => None,
                    };
                    return Ok(Node::Value(found));
                };
                if let Some(b) = scope.get(self.ns, self.name) {
                    return Ok(Node::Value(Some(Passed { def: b.def, vis: b.vis, state: b.state })));
                }
                // A refused expansion explains an otherwise absent name, never a hit.
                if self.refused.is_none() {
                    let refused = match scope {
                        crate::scope_record::ScopeOf::Built(builder) => crate::names::ScopeRead::refused(builder),
                        crate::scope_record::ScopeOf::Exports(exports) => exports.view().refused(),
                    };
                    if let Some((call, why)) = refused {
                        self.refused = Some(DepFailure::Refused { module: source.key, call, why });
                    }
                }
                let chain = other.chain(source.key).ok_or(unread)?;
                Ok(Node::Edges { edges: scope.globs(), krate: other.key(), chain })
            }
        }
        let Some(other) = self.of(module) else { return DepLookup::Walked(Err(DepFailure::NotRead(module))) };
        if let Some(b) = other.scope(module).and_then(|s| s.get(ns, name)) {
            return DepLookup::Direct(b);
        }
        let mut sources = Records { built: self, ns, name, refused: None };
        DepLookup::Walked(match blaze_surface::through_in(&mut sources, Def::module(module), scratch) {
            Ok(Some(p)) => Ok(Some(Binding { def: p.def, vis: p.vis, origin: Origin::Glob, expansion: 0, state: p.state })),
            Ok(None) => sources.refused.map_or(Ok(None), Err),
            Err(blaze_surface::Through::Stop(error)) => Err(error),
            Err(blaze_surface::Through::Unbounded) => Err(DepFailure::Unbounded),
        })
    }
}

/// The only failures a finished dependency walk can produce. All are replayed
/// by the read list, including the identity of a missing source or refused call.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum DepFailure {
    NotRead(ItemKey),
    Refused { module: ItemKey, call: ItemKey, why: blaze_surface::RefusedWhy },
    Unbounded,
}

impl DepFailure {
    pub(crate) fn why(self, start: ItemKey) -> Why {
        match self {
            Self::NotRead(module) => Why::NotRead { module, layer: if module == start { Unheld::Step } else { Unheld::Glob } },
            Self::Refused { module, call, why } => Why::Refused { module, call, why },
            Self::Unbounded => Why::Unbounded,
        }
    }
}

/// Result of [`Built::lookup_tracked_in`]: distinguishes a direct own-binding hit in `module`
/// (which depends ONLY on `module`'s `(ns, name)` binding cell, never its glob edges) from a
/// glob-walked or absent result (which also depends on glob edges or enum variants).
#[derive(Clone, Copy, Debug)]
pub(crate) enum DepLookup {
    Direct(Binding),
    Walked(Result<Option<Binding>, DepFailure>),
}

impl DepLookup {
    #[inline]
    pub(crate) fn binding(self) -> Result<Option<Binding>, DepFailure> {
        match self {
            DepLookup::Direct(b) => Ok(Some(b)),
            DepLookup::Walked(found) => found,
        }
    }

    pub(crate) fn question(self, module: ItemKey, ns: Namespace, name: &str) -> crate::asked::Question<'_> {
        match self {
            DepLookup::Direct(b) => crate::asked::Question::direct_name(module, ns, name, b),
            DepLookup::Walked(found) => crate::asked::Question::lookup(module, ns, name, found),
        }
    }
}

/// A `Name` read of an enum: its variant of the name (a record variant has no value).
fn variant_answer<'v>(variants: impl IntoIterator<Item = Variant<&'v str>>, ns: Namespace, name: &str) -> NameAnswer {
    let hit = variants.into_iter().find(|v| v.name == name && (ns == Namespace::Types || (ns == Namespace::Values && !v.record)));
    match hit {
        Some(v) => NameAnswer::Found {
            def: Def { key: v.key, kind: DefKind::Other },
            vis: Visibility::Public,
            state: BindingState::Determined,
            origin: Origin::Declared,
        },
        None => NameAnswer::Absent,
    }
}

// ---------------------------------------------------------------------------------------------
// Files.

/// A crate's files by path, each with its index in `CrateNames::files`: made once per crate
/// ([`ReadTree::of`]) for every held body's solve to find the crate's files in place.
type FileIndex<'a> = HashMap<&'a str, u32, Alloc<'a>>;

impl<'a> SourceFile<'a> {
    /// Directory outlines have IDs for lowering, but no physical lookup key.
    fn index_physical(&self, index: &mut FileIndex<'a>, id: u32) {
        if let SourceKind::Physical = self.kind {
            index.insert(self.path, id);
        }
    }
}

/// A crate's files: a list by index and an index by path. A body solve's set starts from its
/// finished crate's files read in place (`base`, indices `0..base.len()`, found through
/// `base_index`, [`FileSet::over`]): a body copies none of them, and adds only a file one of
/// its own expansions reads first. A crate's own solve has no base ([`FileSet::new_in`]).
struct FileSet<'a> {
    base: &'a [&'a SourceFile<'a>],
    base_index: Option<&'a FileIndex<'a>>,
    /// The files this solve read itself, numbered after `base`.
    files: GuardedVec<'a, &'a SourceFile<'a>>,
    index: FileIndex<'a>,
    alloc: Alloc<'a>,
}

impl<'a> FileSet<'a> {
    fn new_in(alloc: Alloc<'a>) -> FileSet<'a> {
        FileSet { base: &[], base_index: None, files: GuardedVec::new_in(alloc), index: HashMap::new_in(alloc), alloc }
    }

    /// A body solve's set: its crate's finished files `base`, found by `base_index`.
    fn over(base: &'a [&'a SourceFile<'a>], base_index: &'a FileIndex<'a>, alloc: Alloc<'a>) -> FileSet<'a> {
        FileSet { base, base_index: Some(base_index), files: GuardedVec::new_in(alloc), index: HashMap::new_in(alloc), alloc }
    }

    fn add(&mut self, file: &'a SourceFile<'a>) -> Result<u32, TreeRecordError> {
        let at = self.base.len().checked_add(self.files.len())
            .and_then(|i| u32::try_from(i).ok())
            .filter(|&i| i != u32::MAX)
            .ok_or(TreeRecordError::TooLong { what: "crate files" })?;
        self.files.push(file);
        file.index_physical(&mut self.index, at);
        Ok(at)
    }

    /// File `i`: the base's below its length, then this solve's own.
    /// Only indices from add/find enter the walk. Record paths are looked up
    /// again in this set before lowering, so no serialized file index is used.
    fn at(&self, i: usize) -> &'a SourceFile<'a> {
        match i.checked_sub(self.base.len()) {
            None => self.base[i],
            Some(own) => self.files[own],
        }
    }

}

impl<'a> Files<'a> for FileSet<'a> {
    fn find(&self, path: &str) -> Option<u32> {
        self.index.get(path).or_else(|| self.base_index.and_then(|b| b.get(path))).copied()
    }

    fn text(&self, file: u32) -> &'a str {
        self.at(u32_to_usize(file)).text
    }

    fn outline(&self, file: u32) -> &Outline<'_> {
        &self.at(u32_to_usize(file)).outline
    }
}

/// The source digest used by `SourceFile::id` and transitive code identity.
/// The current FileItems snapshot uses a separate domain, so its id cannot
/// stand in for this digest when reading from records.
pub fn file_id(text: &str) -> ContentId {
    ContentId::of("blaze-scope source file 1", text.as_bytes())
}

/// `text` kept as long as `alloc`.
fn keep<'a>(text: &str, alloc: Bump<'a>) -> &'a str {
    alloc.alloc_str(text)
}

/// A file read and outlined, kept as long as `alloc`.
fn file_of<'a>(path: &'a str, text: &'a str, outlined: Outline<'a>, from: &str, alloc: Bump<'a>) -> &'a mut SourceFile<'a> {
    let package = crate::package_path::PackagePath::of(path, from, alloc);
    let contents = DigestedText { text, id: file_id(text) };
    // With no package prefix the reader's spelling is already the diagnostic path.
    let shown = if from.trim_end_matches('/').is_empty() { path } else { package.as_str() };
    alloc.alloc_val(SourceFile {
        kind: SourceKind::Physical,
        path, package, shown, contents, outline: outlined,
        #[cfg(feature = "records")]
        record_paths: None,
    })
}

#[cfg(feature = "records")]
#[derive(Debug)]
struct RecordPaths<'a> {
    /// For a singleton the last file alone identifies the entire snapshot. Otherwise
    /// compare the arena slice address and length to reject reordered or partial slices.
    snapshot: Option<(usize, usize)>,
    index: FileIndex<'a>,
}

/// Freeze a record snapshot and its reverse lookup together. The reader can
/// lend temporary strings. Only copies in the snapshot arena are published.
#[cfg(feature = "records")]
pub fn record_files_from_text<'a, 's>(
    count: usize,
    edition: Edition,
    from: &str,
    alloc: Bump<'a>,
    mut read: impl FnMut(u32) -> Result<(&'s str, &'s str), &'static str>,
) -> Result<&'a [&'a SourceFile<'a>], &'static str> {
    let end = u32::try_from(count).map_err(|_| "held scope file count exceeds u32")?;
    let Some(last) = end.checked_sub(1) else { return Ok(&[]) };
    let mut index = FileIndex::with_capacity_in(count, alloc.alloc());
    let mut load = |i| {
        let (path, text) = read(i)?;
        let path: &'a str = alloc.alloc_str(path);
        let text: &'a str = alloc.alloc_str(text);
        index.insert(path, i);
        Ok::<_, &'static str>(file_of(path, text, outline(text, edition, alloc.alloc()), from, alloc))
    };
    let first = load(0)?;
    if last == 0 {
        first.record_paths = Some(alloc.alloc_val(RecordPaths { snapshot: None, index }));
        return Ok(alloc.alloc_slice_copy(&[&*first]));
    }
    // Allocate the final slice once. All slots are valid throughout construction and no
    // caller sees the repeated first file, even if a subsequent read fails.
    let first: &'a SourceFile<'a> = first;
    let files = Arena::of(alloc).put_iter((0..count).map(|_| first));
    for (i, slot) in (1..last).zip(files.iter_mut().skip(1)) {
        *slot = load(i)?;
    }
    let file = load(last)?;
    let snapshot = Some((files.as_ptr().addr(), count));
    file.record_paths = Some(alloc.alloc_val(RecordPaths { snapshot, index }));
    *files.last_mut().ok_or("missing final record file")? = file;
    Ok(files)
}

#[cfg(feature = "records")]
fn record_paths<'a>(files: &'a [&'a SourceFile<'a>], bump: Bump<'a>) -> Result<&'a FileIndex<'a>, TreeRecordError> {
    u32::try_from(files.len()).map_err(|_| TreeRecordError::TooLong { what: "record files" })?;
    // An arbitrary slice may reorder or subset the same files. Only reuse
    // the index for the precise, immutable snapshot that owns it.
    if let Some(paths) = files.last().and_then(|file| file.record_paths).filter(|paths| match paths.snapshot {
        Some(identity) => identity == (files.as_ptr().addr(), files.len()),
        None => files.len() == 1,
    }) {
        return Ok(&paths.index);
    }
    // Standalone hosts built from CrateNames have no shared snapshot.
    let mut paths = FileIndex::with_capacity_in(files.len(), bump.alloc());
    for (file, i) in files.iter().zip(0u32..) {
        file.index_physical(&mut paths, i);
    }
    Ok(bump.alloc_val(paths))
}

#[cfg(all(test, feature = "records"))]
#[test]
fn stretches_borrow_the_same_record_paths_only_for_the_original_slice() -> Result<(), TreeRecordError> {
    let arena = crate::tests::SyncFrame::new();
    let bump = arena.bump();
    let paths = ["/pkg/lib.rs", "/pkg/z.rs", "/pkg/a.rs"];
    let files = record_files_from_text(paths.len(), Edition::E2021, "/pkg", bump, |i| {
        let path = paths.get(u32_to_usize(i)).copied().ok_or("file index")?;
        Ok((path, "fn f() {}"))
    }).map_err(|what| TreeRecordError::Malformed { what })?;
    let index = record_paths(files, bump)?;
    for _ in 0..100 {
        assert!(core::ptr::eq(index, record_paths(files, bump)?));
    }
    assert_eq!(index.get("/pkg/z.rs"), Some(&1));
    let [first, second, third] = files else {
        return Err(TreeRecordError::Malformed { what: "expected three snapshot files" });
    };
    let reordered = [*second, *first, *third];
    assert_eq!(record_paths(&reordered, bump)?.get("/pkg/z.rs"), Some(&0));
    let suffix = record_paths(&files[1..], bump)?;
    assert_eq!(suffix.get("/pkg/lib.rs"), None);
    assert_eq!(suffix.get("/pkg/a.rs"), Some(&1));
    let other = record_files_from_text(1, Edition::E2021, "/pkg", bump, |_| Ok(("/pkg/a.rs", "")))
        .map_err(|what| TreeRecordError::Malformed { what })?;
    assert_eq!(record_paths(other, bump)?.get("/pkg/a.rs"), Some(&0));
    Ok(())
}

/// Owned 16-aligned copy of a record's bytes: drops its buffer instead of freezing in a bump arena.
pub(crate) struct AlignedBuf<'a> {
    bytes: Guarded<'a, Vec<u8>>,
    pad: usize,
}

impl<'a> AlignedBuf<'a> {
    pub(crate) fn copy_from(bytes: &[u8], alloc: Alloc<'a>) -> AlignedBuf<'a> {
        with alloc = alloc {
            Self::copy_in(bytes)
        }
    }

    fn copy_in(bytes: &[u8]) -> Self using alloc: Alloc<'a> {
        const ALIGN: usize = blaze_format::ALIGN;
        let mut buf = guard(Vec::with_capacity(bytes.len() + ALIGN), alloc);
        let pad = buf.0.as_ptr().align_offset(ALIGN).min(ALIGN);
        buf.0.resize(pad, 0);
        buf.0.extend_from_slice(bytes);
        AlignedBuf { bytes: buf, pad }
    }

    pub(crate) fn as_slice(&self) -> &[u8] {
        self.bytes.0.as_slice().get(self.pad..).unwrap_or(&[])
    }
}

/// Zero-copy 16-byte alignment helper: returns `bytes` directly without copying when already
/// 16-byte aligned (the common case for CAS `mmap` records and 16B-padded `CrateScope` sections),
/// copying into `alloc` only when unaligned.
#[inline]
pub fn aligned_ref<'a>(bytes: &'a [u8], alloc: Bump<'a>) -> &'a [u8] {
    if bytes.is_empty() || bytes.as_ptr().align_offset(16) == 0 {
        bytes
    } else {
        aligned(bytes, alloc)
    }
}

pub fn aligned<'a>(bytes: &[u8], alloc: Bump<'a>) -> &'a [u8] {
    const ALIGN: usize = blaze_format::ALIGN;
    // A slice spans at most isize::MAX bytes. ALIGN is 16, so adding
    // the maximum byte padding cannot overflow usize.
    let capacity = bytes.len() + (ALIGN - 1);
    let buf = Arena::of(alloc).put_iter((0..capacity).map(|_| 0u8));
    let pad = buf.as_mut_ptr().align_offset(ALIGN);
    // A byte pointer needs at most ALIGN - 1 bytes of padding.
    let (_, tail) = buf.split_at_mut(pad);
    let (aligned, _) = tail.split_at_mut(bytes.len());
    aligned.copy_from_slice(bytes);
    aligned
}

// ---------------------------------------------------------------------------------------------
// One crate.

/// What the lowering of the walked modules gives.
struct Lowering<'a> {
    /// What each lowered module's record is written from, by its place in `at`.
    decls: GuardedVec<'a, Guarded<'a, DeclsBuilder<'a, &'a str>>>,
    /// The index in the tree of each module lowered, ascending (the root's first when it is).
    at: GuardedVec<'a, usize>,
    tables: Tables<'a>,
    prelude: Option<PreludeImport<'a, 'a>>,
    macro_use: GuardedVec<'a, crate::task::MacroUseImport<'a, 'a>>,
    macro_exports: GuardedVec<'a, (&'a str, ItemKey, MacroShapes)>,
    /// The files' bodies that may write an impl in a block, in module then text order.
    bodies: GuardedVec<'a, crate::task::BodySrc<'a>>,
}

#[expect(clippy::too_many_arguments, reason = "one crate's every input, named")]
pub(crate) fn resolve_one<'a, S: SourceTexts<'a>, P: Par>(
    graph: &CrateGraph<'a, &'a str>,
    input: &CrateInput<'a>,
    id: CrateId,
    source: usize,
    built: &Built<'_, 'a>,
    sources: &S,
    par: &P,
    prepares: &'a Prepares<'a>,
    kept: &crate::expansions::KeptExpansions<'_, 'a>,
    bump: Bump<'a>,
) -> Result<CrateNames<'a>, NamesError<'a>> {
    resolve_one_with(graph, input, id, source, built, sources, par, prepares, kept, ResolveOpts::default(), bump)
}

#[expect(clippy::too_many_arguments, reason = "one crate's every input, named")]
pub(crate) fn resolve_one_with<'a, 'r, 'p: 'a, S: SourceTexts<'a>, P: Par>(
    graph: &CrateGraph<'a, &'a str>,
    input: &CrateInput<'a>,
    id: CrateId,
    source: usize,
    built: &Built<'_, 'a>,
    sources: &S,
    par: &P,
    prepares: &'r Prepares<'p>,
    kept: &crate::expansions::KeptExpansions<'_, 'a>,
    opts: ResolveOpts<'a>,
    bump: Bump<'a>,
) -> Result<CrateNames<'a>, NamesError<'a>> {
    #[cfg(not(feature = "parallel"))]
    let opts = ResolveOpts { parallel_bump: None, par_workers: 1, ..opts };
    let alloc = bump.alloc();
    // The crate's index for `sources`: its graph id in a whole-set call, the caller's index
    // in a per-crate one ([`crate::crate_scope::resolve_crate`]).
    let index = source;
    let edition = input.edition;
    let root = graph.sysroot();
    let library_keys = root.macro_libraries().map(|slot| match slot {
        Some(owner) if owner == id => Some(input.key),
        Some(owner) => built.at(owner.index()).map(|dep| dep.key()),
        None => None,
    });
    // `input.cfg` already holds the build script's `cargo:rustc-cfg`s: the caller joins them
    // (blaze-world's `ScriptOutputs`), as the crate's key does.
    let cfg = Cfg::from_atoms(input.cfg, alloc).with_blaze_edition(input.implicit.std.blaze_edition());
    let mut notes: GuardedVec<'a, NamesNote<'a>> = GuardedVec::new_in(alloc);

    // Rust 2024 and Blaze share syntax. Only the package's Blaze edition opts in.
    let inventory = if input.implicit.std.blaze_edition().is_some_and(edition::BlazeEdition::allows_dir_modules) {
        sources.dir_modules(index, input.root)
            .map_err(|error| NamesError::SourceUnread { krate: input.name, error })?
    } else {
        None
    };
    // A one-group solve handed the module tree record reads, outlines and lowers its members'
    // files alone (tree_record.rs); every other solve walks the files from the root.
    let held_tree = par.names_members().and_then(|m| m.tree.map(|b| (m, aligned(b, bump))));
    // A member that moved the tree (its walk rows, `mod` lines or exports are not the record's,
    // or it is in no row) makes the tree again from the files, as the record's inputs moved:
    // the solve's `tree_record` is then the new one.
    // A record's written mod rows cannot attest that no new sibling appeared.
    let from_record = match held_tree.filter(|_| inventory.is_none()) {
        Some((members, bytes)) => from_tree_record(graph, input, id, index, edition, &cfg, built, sources, par, members, bytes, &opts, &mut notes, bump)?,
        None => None,
    };
    if held_tree.is_some() && from_record.is_none() {
        par.names_part(crate::task::NamesPart::TreeAgain);
    }
    let prepared = match from_record {
        Some(prepared) => prepared,
        None => walked_files(graph, input, id, index, edition, &cfg, built, sources, inventory, par, &opts, &mut notes, bump)?,
    };
    let Prepared { set, mut tree, mut low, listed, root_attrs, root_bytes, record, cfg_version } = prepared;
    let root_key = tree.modules.first().ok_or(NamesError::TreeRecord {
        krate: input.name,
        error: TreeRecordError::Malformed { what: "missing root module" },
    })?.key;
    let cfg = cfg.with_cfg_version(cfg_version);

    // DeclsBuilder::from is the identity on a successful write/read, except that it
    // borrows all names from the record. Keep the original long-lived builders from
    // lower_modules instead (allocated on parallel_bump for a parallel lowering).
    // Only the decoded parent (zero denotes None) needs to cross the scratch boundary.
    par.stage(crate::task::Stage::Decls);
    let at = low.at.as_slice();
    let krate = input.key;
    let validate = |i: usize, d: &DeclsBuilder<'_, &'a str>, home: Bump<'a>| {
        let Some((module, info)) = module_info(krate, &tree, i) else {
            return Err(RecordError::NotRead(FormatError::Invalid { at: 0, what: "invalid module or parent index" }));
        };
        crate::task::Scratch::run(&|work| par.call_scratch(work), Arena::of(home), |scratch| {
            let bytes = d.write(module, &info, scratch.alloc()).map_err(RecordError::Refused)?;
            let view = ModuleDeclsView::read(aligned_ref(&bytes, scratch.bump())).map_err(RecordError::NotRead)?;
            let checked: ModuleInfo<&'a str> = ModuleInfo { parent: view.info().parent, ..info };
            Ok(checked)
        })
    };
    // Preserve every refusal in module order, including the first one, as in serial.
    let mut decls: HashMap<ItemKey, (ModuleInfo<&'a str>, Guarded<'a, DeclsBuilder<'a, &'a str>>), Alloc<'a>> = HashMap::new_in(alloc);
    let mut commit = |i: usize, d: Guarded<'a, DeclsBuilder<'a, &'a str>>, result: Result<ModuleInfo<&'a str>, RecordError>| {
        let module = tree.modules.get(i).ok_or(NamesError::TreeRecord {
            krate: input.name,
            error: TreeRecordError::Malformed { what: "declaration module index" },
        })?.key;
        match result {
            Ok(info) => {
                decls.insert(module, (info, d));
            }
            Err(error) => notes.push(NamesNote::DeclsRecord { module, error }),
        }
        Ok::<(), NamesError<'a>>(())
    };
    let batch_decls = opts.par_workers > 1 && at.len() >= 8;
    if let Some(shared) = opts.parallel_bump.filter(|_| batch_decls) {
        let builders = low.decls.as_slice();
        let mut checked: GuardedVec<'a, Result<ModuleInfo<&'a str>, RecordError>> = GuardedVec::with_capacity_in(at.len(), alloc);
        par.map(at.len(), |j| match at.get(j).zip(builders.get(j)) {
            Some((&i, builder)) => validate(i, &builder.0, shared),
            None => Err(RecordError::NotRead(FormatError::Invalid { at: 0, what: "declaration batch index" })),
        }, &mut checked);
        for ((&i, d), result) in at.iter().zip(low.decls).zip(checked) {
            commit(i, d, result)?;
        }
    } else {
        for (&i, d) in at.iter().zip(low.decls) {
            let result = validate(i, &d.0, bump);
            commit(i, d, result)?;
        }
    }
    let root_record = |error| NamesError::RootRecord { krate: input.name, error };
    let view = CrateRootView::read(root_bytes).map_err(|e| root_record(RecordError::NotRead(e)))?;
    let mut crate_root_record = with alloc = alloc { guard(CrateRootBuilder::from(&view), alloc) };
    // The module tree record: only built when group solves or `BlockScopes::Bodies` read it
    // (skipping the dead re-walk and serialization on the engine `CrateScope` path).
    let needs_tree_record = par.names_groups()
        || par.names_members().is_some()
        || par.block_scopes() == crate::surface::BlockScopes::Bodies;
    let mut tree_record: &'a [u8] = match &record {
        Some((bytes, _)) => bytes,
        None if needs_tree_record => {
            let written = tree_record_of(&set, &tree, &decls, &low.tables.macros, &low.tables.enums, &cfg, edition, &crate_root_record.0.tools, root_attrs, root_bytes, bump);
            aligned(&written.map_err(|error| NamesError::TreeRecord { krate: input.name, error })?, bump)
        }
        None => &[],
    };
    // Keep source-file lookup maps (`macros`, `calls`, `enums`) immutable in `base.tables` for
    // lock-free reads across all parallel workers, while moving `low.tables`'s bulk tables
    // (`texts`, `members`, `impls`, ...) straight into `run.tables` so Stage::Publish never
    // rehashes and merges two large tables (saves ~40 MB on `core`).
    let mut base_tables = Tables::new_in(alloc);
    core::mem::swap(&mut base_tables.macros, &mut low.tables.macros);
    core::mem::swap(&mut base_tables.calls, &mut low.tables.calls);
    core::mem::swap(&mut base_tables.enums, &mut low.tables.enums);
    let run = Run::with_tables_in(set, prepares, low.tables, alloc);
    let both_files = Lock::new("names.both_files", GuardedVec::new_in(alloc));
    let mut done;
    let added_externs: GuardedVec<'a, (&'a str, ItemKey)>;
    let final_macro_use: Option<blaze_surface::MacroUsePrelude<'a, &'a str>>;
    let shapes: GuardedVec<'a, crate::GroupShape<'a>>;
    let cuts: GuardedVec<'a, ((ItemKey, u32), u32)>;
    let used_dep_prefixes: GuardedVec<'a, [u8; 8]>;
    {
        let base = Base {
            index,
            key: input.key,
            library_keys: &library_keys,
            edition,
            blaze_edition: input.implicit.std.blaze_edition(),
            defaults: edition::default_extensions_for_path(input.root, input.implicit.std.default_extensions()),
            shown_from: input.shown_from,
            #[cfg(feature = "build-script")]
            script: input.script,
            cfg: &cfg,
            tree: &tree,
            both_files: Some(&both_files),
            tables: &base_tables,
            #[cfg(feature = "records")]
            record_macros: None,
            decls: &decls,
            root: &crate_root_record.0,
            record: record.as_ref().map(|r| &r.1),
            built,
            sources,
            listed: listed.is_some(),
            proc_macro: input.implicit.proc_macro,
            kept,
            // D189's seam: under `Bodies` the crate solve holds every body's blocks for the
            // body's own solve (`crate::body_scope`); no block is a module of the crate.
            blocks: match par.block_scopes() {
                crate::surface::BlockScopes::Modules => BlocksAt::Crate,
                crate::surface::BlockScopes::Bodies => BlocksAt::Held,
            },
            made_before: None,
            alloc,
            bump,
        };
        let mark = |stage: crate::task::Stage| par.stage(stage);
        let part = |part: ExpandPart, macro_name: &str, size: usize| par.expand_part(part, macro_name, size);
        let seen = |def: ItemKey, input: &str| par.expand_call(def, input);
        // Where each macro call's working memory is held (lane N5): the Par's scratch, reset
        // after each call, or (`Scratch::Kept`) the crate's allocator.
        let scratch = |work: &mut dyn FnMut(Arena<'_>)| par.call_scratch(work);
        let cx = FillCx { base: &base, run: &run, facts: Facts { base: &base, run: &run }, mark: &mark, part: &part, seen: &seen, scratch: &scratch };
        // Finish the files' blocks before solving. Keep the coordinator's DFS
        // stack in solve scratch so workers may borrow call scratch independently.
        par.stage(crate::task::Stage::Solve);
        par.names_part(crate::task::NamesPart::Blocks);
        let mut discover = |scratch: Alloc<'_>| blocks_of(&base, &run, &low.bodies, None, scratch, None, opts.body_workers(par));
        if opts.body_workers(par).is_none() {
            crate::task::Scratch::run(&scratch, Arena::of(bump), |s| discover(s.alloc()));
        } else if par.solve_scratch(&mut discover) == crate::task::Scratch::Kept {
            discover(alloc);
        }
        let places = |m: ItemKey| run.block_places.get_copied(shard_of_item_key(m), &m);
        let expand_batch = |batch: &[(ItemKey, Def)]| {
            cx.expand_batch(batch, par, &opts);
        };
        let made = |out: &mut GuardedVec<'_, ItemKey>| run.append_made(&[], out);
        let names_part = |p: crate::task::NamesPart| par.names_part(p);
        // Record each body's own position independently of its block modules.
        let cut_sites = |sites: &mut GuardedVec<'_, BodySite>, values: &mut GuardedVec<'_, (ItemKey, u32)>| {
            sites.extend_from_slice(run.body_sites.lock().as_slice());
            run.tables.values_places(values);
        };
        let solve_scratch = |work: &mut dyn FnMut(Alloc<'_>)| par.solve_scratch(work);
        let solved = crate::cells::solve_and_write(
            &cx.facts,
            built,
            &cx.facts,
            &places,
            root_key,
            &expand_batch,
            &made,
            &cut_sites,
            par.decide_check(),
            par.decide_plant(),
            par.names_groups(),
            par.names_members(),
            &names_part,
            &solve_scratch,
            par,
            opts.parallel_bump.map(Bump::alloc),
            opts.par_workers,
            bump,
        )
            .map_err(|error| NamesError::Cells { krate: input.name, error })?;
        if let Some(check) = &solved.decide {
            par.decided(input.name, check);
        }
        done = solved.done;
        added_externs = solved.added_externs;
        final_macro_use = solved.final_macro_use;
        shapes = solved.groups;
        cuts = solved.cuts;
        used_dep_prefixes = solved.used_dep_prefixes;
    }
    // The extern prelude of the record is the whole one: the root's macro-written `extern crate`
    // items' names too (libc's `cfg_if! { extern crate rustc_std_workspace_core as core; }`
    // under `no_core`), which a walk over the record (names.rs `walk`, `lexical`) reads; none of
    // them was in it before (cells R8), so the merge only adds.
    let mut root_changed = false;
    if !added_externs.is_empty() {
        let prelude = &mut crate_root_record.0.extern_prelude;
        with alloc = alloc {
            prelude.extend_from_slice(&added_externs);
            stable_order(prelude.as_mut_slice(), |a, b| a.0.cmp(b.0));
        }
        crate::guarded::dedup_sorted_by_key(prelude, |it| it.0);
        root_changed = true;
    }
    // Macro-written root `#[macro_use] extern crate` items' dependency roots (and allowlists) also
    // belong in the crate root record's `#[macro_use]` prelude in canonical expanded source order
    // (e.g. reqwest's `if_hyper! { #[macro_use] extern crate doc_comment; }`), so downstream
    // lexical lookups, body solves, and incremental one-group solves all see them.
    if let Some(macro_use) = final_macro_use {
        crate_root_record.0.macro_use = macro_use;
        root_changed = true;
    }
    let root_differs = root_changed || record.as_ref().map_or(false, |(_, rec)| rec.crate_root != root_bytes);
    if root_differs && !tree_record.is_empty() {
        let updated_root = crate_root_record.0
            .write(alloc)
            .map_err(|e| NamesError::RootRecord { krate: input.name, error: RecordError::Refused(e) })?;
        let updated_root = aligned(&updated_root, bump);
        let mut tr = TreeRecord::read(tree_record, alloc)
            .map_err(|error| NamesError::TreeRecord { krate: input.name, error })?;
        if tr.crate_root != updated_root {
            tr.crate_root = updated_root;
            let rewritten = tr.write(alloc).map_err(|error| NamesError::TreeRecord { krate: input.name, error })?;
            tree_record = aligned(&rewritten, bump);
        }
    }
    // Synthesize the proc-macro crate's `_DECLS` harness static AFTER macro expansion completes
    // so macro-generated `#[proc_macro*]` exports (e.g. `derive_more-impl`'s `create_derive!`)
    // appear alongside direct root declarations in deterministic order.
    let mut proc_exports: GuardedVec<'a, crate::task::ProcHarnessEntry<'a>> = GuardedVec::new_in(alloc);
    if input.implicit.proc_macro {
        let mut expanded: GuardedVec<'a, (ItemKey, u32, crate::task::ProcHarnessEntry<'a>)> = GuardedVec::new_in(alloc);
        run.tables.for_each_proc_harness(|(at, ord, entry)| match at {
            At::File(_) => proc_exports.push(entry),
            At::Expansion(call) => expanded.push((call, ord, entry)),
        });
        expanded.sort_unstable_by_key(|(call, ord, _)| (*call, *ord));
        proc_exports.extend(expanded.into_iter().map(|(_, _, entry)| entry));
        let call = crate::task::proc_macro_harness_call(input.key);
        let root = root_key;
        let text = crate::task::proc_macro_harness_text(&proc_exports, bump);
        let origins = Err(crate::expansion_origins::OriginsError::Rewritten { what: "a proc-macro crate's harness (`_DECLS`)" });
        let made: &'a ExpansionText<'a> = bump.alloc_val(ExpansionText::new(text, outline(text, edition, alloc), origins));
        if let Some(error) = made.outline.errors().first() {
            notes.push(NamesNote::Expand {
                call,
                at: Some(Loc { file: 0, offset: 0 }),
                note: ExpandNote::NotItems { macro_name: HARNESS_NAME, message: made.outline.message(error) },
            });
        } else {
            let fragment = Fragment {
                synthetic_blocks: &[],
                module: root,
                owner: call,
                text,
                outline: &made.outline,
                items: None,
                at: Where::Expansion(Loc { file: 0, offset: 0 }),
                depth: 1,
                made: false,
                members_of: None,
                written: input.root,
                kept: None,
                marks: None,
                tokens: FragmentTokens::from_option(None),
            };
            let out = lower_in(
                LowerCx {
                    krate: input.key,
                    tools: &crate_root_record.0.tools,
                    edition,
                    cfg: &cfg,
                    walked: &tree,
                    procs: ProcDecls::Module { here: &[] },
                    entry: false,
                    harness: false,
                    order: sources.attr_order(),
                },
                fragment,
                alloc,
                bump,
            );
            add_lowered(&run, call, At::Expansion(call), None, out);
            run.expansions.insert(shard_of_item_key(call), call, Expansion::empty_with(Some(made)));
        }
    }
    par.stage(crate::task::Stage::Publish);
    let mut both_files = both_files.into_inner();
    both_files.sort_unstable_by_key(|at| (at.file, at.offset));
    tree.notes.extend(both_files.into_iter().map(|at| crate::task::WalkNote::BothFiles { at }));
    let Run {
        files,
        tables,
        expansions,
        made,
        made_keys: _,
        notes: run_notes,
        block_places: _,
        body_sites: _,
        prepares: _,
        held: held_bodies,
        shadowed_macros: _,
        shadowed_init: _,
    } = run;
    let made = made.into_map(alloc);
    let expansions = expansions.into_map(alloc);
    let mut in_made: GuardedVec<'a, (&'a str, ItemKey, MacroShapes)> = GuardedVec::new_in(alloc);
    for module in made.values() {
        in_made.extend(module.decls.0.macro_rules.iter().filter(|r| r.export).map(|r| (r.name, r.def, r.shapes)));
    }
    let duplicates = with alloc = alloc {
        crate::task::publish_expanded_exports(&mut done, &in_made, root_key, &mut crate_root_record.0)
    };
    for name in duplicates {
        notes.push(NamesNote::Root(RootNote::MacroExportedTwice { name }));
    }
    // Each refused call into its module's scope: what a dependent's lookup behind it reads.
    crate::refused::write_refused(&mut done, &expansions, alloc);
    // E4: each group's record, over the final scopes and its members' expansions.
    let made_text = |call: ItemKey| expansions.get(&call).and_then(|x| x.made).map(|m| m.text);
    par.names_part(crate::task::NamesPart::Records);
    let groups = crate::write_groups(&shapes, &done, &made_text, alloc).map_err(|error| NamesError::Cells { krate: input.name, error: crate::cells::Unwritten::Groups(error) })?;

    // The held bodies (D189 step 4), by key (the fill's threads held them in no fixed order),
    // each with its cut of its module's textual sequence.
    let mut bodies: GuardedVec<'a, HeldBody<'a>> = GuardedVec::new_in(alloc);
    let held = with alloc = alloc { held_bodies.into_vec() };
    bodies.extend(held.into_iter().map(|(src, writer)| HeldBody {
        src,
        writer,
        cut: cuts.binary_search_by_key(&src.place, |c| c.0).ok().and_then(|i| cuts.get(i)).map(|c| c.1),
    }));
    bodies.sort_unstable_by_key(|b| b.src.key);
    let files = files.into_files();
    let tables_all = tables.into_tables(base_tables);
    // Both the walk and TreeRecord require parents to precede their children.
    let walked = tree.modules.iter().map(|m| (m.key, m.parent.map(|i| tree.modules[i].key)));
    let chains = module_chains(walked.chain(made.iter().map(|(&key, m)| (key, m.info.parent))), |_| None, bump)
        .map_err(|error| NamesError::Cells { krate: input.name, error })?;
    let mut sorted_run_notes = with alloc = alloc { run_notes.into_vec() };
    with alloc = alloc { stable_order(sorted_run_notes.as_mut_slice(), |a, b| note_sort_key(a).cmp(&note_sort_key(b))); }
    notes.extend(sorted_run_notes);
    // Read the graph even for a reused tree. The finished root may contain
    // macro-written aliases and omits nameable but unimported sysroot crates.
    #[cfg(feature = "records")]
    let code_externs = (|| {
        let unit = graph.get(id)?;
        if unit.name != input.name || unit.edition != edition || unit.implicit != input.implicit {
            return None;
        }
        let externs = graph.try_externs(id, root_attrs)?;
        let injected = |name: &str| externs.prelude.binary_search_by(|d| d.name.cmp(name)).is_ok();
        if externs.dropped.iter().any(|d| d.why == ExternGone::NotInGraph && !injected(d.name)) {
            return None;
        }
        let mut edges = GuardedVec::with_capacity_in(externs.deps.len(), alloc);
        for dep in externs.deps.iter() {
            edges.push((dep.name, built.at(dep.krate.index())?.key(), injected(dep.name)));
        }
        Some(edges)
    })();
    let mut names = CrateNames {
        name: input.name,
        key: input.key,
        library_keys,
        edition,
        implicit: input.implicit,
        proc_key: if input.implicit.proc_macro { sources.proc_macro_key(index) } else { None },
        cfg,
        root_attrs,
        #[cfg(feature = "records")]
        code_externs,
        files,
        root: root_key,
        tree,
        tree_record,
        decls,
        crate_root: crate_root_record,
        chains,
        tables: tables_all,
        made,
        expansions,
        done,
        groups,
        notes,
        bodies,
        values: GuardedVec::new_in(alloc),
        proc_exports,
        used_dep_prefixes,
    };
    // The `link_name`/`export_name` values written as macro calls, each expanded at its item's
    // place over the finished names (crate::attr_values), by the host a call there has: its
    // file, its module's path, the crate's environment (and its build script's outputs).
    if names.tables.values.iter().any(|site| u32_to_usize(site.loc.file) >= names.files.len()) {
        return Err(NamesError::TreeRecord {
            krate: input.name,
            error: TreeRecordError::Malformed { what: "attribute value file index" },
        });
    }
    // value_rows visits a sorted copy of exactly the sites checked above.
    let host_of = |site: &crate::attr_values::ValueSite<'a>| {
        let file = names.files[u32_to_usize(site.loc.file)];
        let in_body = names.made.get(&site.module).map_or(false, |it| it.in_body);
        Host {
            cfg: &names.cfg,
            library_keys: &library_keys,
            blaze_edition: input.implicit.std.blaze_edition(),
            file: ExpansionFile::new(file, site.loc.offset),
            package: input.shown_from,
            included: None,
            krate: index,
            shown: core::cell::OnceCell::new(),
            call_name: site.attr,
            call_shape: CallShape::FnLike,
            module_path: names.path_of(site.module),
            in_body,
            sources,
            bump,
        }
    };
    #[cfg(feature = "build-script")]
    let values = match input.script {
        Some(out) => crate::attr_values::value_rows(&names, built, &cuts, &|site: &crate::attr_values::ValueSite<'a>| {
            crate::refused::Watched::new(host_of(site), None).script(out)
        }, bump),
        None => crate::attr_values::value_rows(&names, built, &cuts, &host_of, bump),
    };
    #[cfg(not(feature = "build-script"))]
    let values = crate::attr_values::value_rows(&names, built, &cuts, &host_of, bump);
    names.values = values;
    Ok(names)
}

// ---------------------------------------------------------------------------------------------
// One body's blocks (D189 step 4).

/// What one held body's own solve made ([`solve_held_body`]): the modules its blocks are (each
/// block that writes an item, the blocks around it, every block of a body lowered in them, and
/// every module an expansion in them wrote), their scopes, what their items add to the
/// tables, and what the solve read outside the body.
#[derive(Debug)]
pub struct BodySolved<'a> {
    /// Each module the body's blocks made, its scope, by key.
    pub scopes: GuardedVec<'a, (ItemKey, Guarded<'a, ScopeBuilder<'a, &'a str>>)>,
    /// How many of the crate's modules outside the body the solve made (its module's chain,
    /// their `#[macro_use]` children, and what its lookups reached): the profile's "modules
    /// made for body solves". Bounded by what the body reads, not by its crate's modules.
    pub made_outside: usize,
    /// The same modules' places and declarations.
    pub made: HashMap<ItemKey, MadeModule<'a>, Alloc<'a>>,
    /// Chains of the body's made modules, including their outer crate ancestry.
    pub chains: ModuleChains<'a>,
    /// The body's outermost block modules (each keyed by [`make_blocks`] from the body), sorted.
    pub outermost: GuardedVec<'a, ItemKey>,
    /// What the blocks' items add: their impls (`impls`), macros, calls, item texts, members.
    pub tables: Tables<'a>,
    pub expansions: HashMap<ItemKey, Expansion<'a>, Alloc<'a>>,
    pub notes: GuardedVec<'a, NamesNote<'a>>,
    pub reads: BodyReads<'a>,
}

/// What a body's own solve read outside its own text: the read list its record is valid by
/// (`crate::body_scope`).
#[derive(Debug)]
pub struct BodyReads<'a> {
    /// The crate's finished modules a name lookup of the blocks read, sorted.
    pub modules: GuardedVec<'a, ItemKey>,
    /// The crate's enums asked of, sorted.
    pub enums: GuardedVec<'a, ItemKey>,
    /// The crate's own macros (its tables', not the body's) the blocks' calls expanded, each
    /// with its source's digest ([`crate::asked::macro_digest`]), sorted.
    pub macros: GuardedVec<'a, (ItemKey, ContentId)>,
    /// Every question asked of the dependencies, as a read list record ([`crate::asked::encode`]).
    pub deps: GuardedVec<'a, u8>,
}

/// Why a held body's blocks were not solved, naming the body (rules 3, 19).
#[derive(Clone, Debug)]
pub enum BodySolveError<'a> {
    /// The supplied dependency records cannot route an item to a unique crate.
    Dependencies { body: ItemKey, why: &'static str },
    /// The crate's module tree record, which places every walked module for the body solve,
    /// does not read.
    TreeRecord { body: ItemKey, error: crate::tree_record::TreeRecordError },
    /// The proc-macro crate's compiled module was missing or unreadable, so its exports
    /// could not be read (rule 3: never fall back silently to parsing source text).
    ProcExports { body: ItemKey, krate: &'a str, why: &'a str },
    /// The cell core wrote no scopes for the body's blocks.
    Cells { body: ItemKey, error: crate::cells::Unwritten },
    /// Reading the crate's `ItemsRecord` failed while solving from persisted records (D189).
    #[cfg(feature = "records")]
    Items { body: ItemKey, error: crate::items_record::ItemsRecordError },
    /// The held body's owning file or expansion text was absent or out of bounds (D189).
    #[cfg(feature = "records")]
    HeldBodySource { body: ItemKey, why: &'static str },
    /// An expansion read while solving this body has malformed origin data.
    #[cfg(feature = "records")]
    Origins { body: ItemKey, error: crate::expansion_origins::OriginsError },
}

impl fmt::Display for BodySolveError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            BodySolveError::Dependencies { body, why } => write!(f, "body {body:?}: dependency records: {why}"),
            BodySolveError::TreeRecord { body, error } => write!(f, "body {body:?}: the crate's module tree record: {error:?}"),
            BodySolveError::ProcExports { body, krate, why } => write!(f, "body {body:?}: crate `{krate}`: its proc-macro module exports could not be read: {why}"),
            BodySolveError::Cells { body, error } => write!(f, "body {body:?}: its blocks: {error}"),
            #[cfg(feature = "records")]
            BodySolveError::Items { body, error } => write!(f, "body {body:?}: the crate's items record: {error:?}"),
            #[cfg(feature = "records")]
            BodySolveError::HeldBodySource { body, why } => write!(f, "body {body:?}: held body source unavailable: {why}"),
            #[cfg(feature = "records")]
            BodySolveError::Origins { body, error } => write!(f, "body {body:?}: {error}"),
        }
    }
}

/// The dependencies one crate's body solves read ([`solve_held_body`]): every crate's slot
/// but the crate's own, whose keys are its finished scopes'. Made once per crate and lent to
/// each of its bodies: from the whole graph's names ([`BodyDeps::of_names`]) or from a
/// per-crate solve's records (crate_scope.rs, `BodyDeps::of_built`).
pub struct BodyDeps<'r, 'a> {
    slots: GuardedVec<'a, Option<Dep<'a>>>,
    // A record-backed body can still have dependencies supplied by a solved graph.
    library_keys: Option<[Option<CrateItemKey>; 4]>,
    // The infallible record constructor retains a refusal until the first solve.
    by_prefix: Result<&'r HashMap<[u8; 8], usize, Alloc<'a>>, &'static str>,
}

impl<'r, 'a> BodyDeps<'r, 'a> {
    /// The dependencies of crate `krate` of `names`.
    pub fn of_names(names: &'r Names<'a>, krate: usize, alloc: Alloc<'a>) -> BodyDeps<'r, 'a> {
        let mut slots: GuardedVec<'a, Option<Dep<'a>>> = GuardedVec::from_slice_in(&names.slots, alloc);
        if let Some(own) = slots.get_mut(krate) {
            *own = None;
        }
        let library_keys = Some(names.library_keys());
        BodyDeps { slots, library_keys, by_prefix: Ok(&names.by_prefix) }
    }

    /// The dependencies a per-crate solve read (its own slot is already `None`).
    pub(crate) fn of_built(built: &Built<'r, 'a>, alloc: Alloc<'a>) -> BodyDeps<'r, 'a> {
        BodyDeps { slots: GuardedVec::from_slice_in(built.crates, alloc), library_keys: None, by_prefix: Ok(built.by_prefix) }
    }

    /// Builds [`BodyDeps`] directly from opened in-place [`crate::scope_record::DepRecord`]s
    /// (D189 record-backed `BodyScope` solves without retaining in-memory `Names`).
    pub fn of_dep_records(
        records: &[(usize, crate::scope_record::DepRecord<'a>)],
        count: usize,
        bump: Bump<'a>,
    ) -> BodyDeps<'a, 'a> {
        let alloc = bump.alloc();
        let mut slots: GuardedVec<'a, Option<Dep<'a>>> = GuardedVec::with_capacity_in(count, alloc);
        slots.resize(count, None);
        let mut by_prefix: HashMap<[u8; 8], usize, Alloc<'a>> = HashMap::with_capacity_in(records.len(), alloc);
        for &(idx, dep_rec) in records {
            let Some(slot) = slots.get_mut(idx) else {
                return BodyDeps { slots, library_keys: None, by_prefix: Err("crate index past the slot count") };
            };
            if slot.is_some() {
                return BodyDeps { slots, library_keys: None, by_prefix: Err("two dependency records in one slot") };
            }
            if by_prefix.insert(dep_rec.key().prefix(), idx).is_some() {
                return BodyDeps { slots, library_keys: None, by_prefix: Err("two dependency records share an item prefix") };
            }
            *slot = Some(Dep::InPlace(bump.alloc_val(dep_rec)));
        }
        let by_prefix: &'a HashMap<[u8; 8], usize, Alloc<'a>> = bump.alloc_val(by_prefix);
        BodyDeps { slots, library_keys: None, by_prefix: Ok(by_prefix) }
    }

    fn built<'s>(&'s self, body: ItemKey, asked: &'s crate::asked::Asked<'a>) -> Result<Built<'s, 'a>, BodySolveError<'a>> {
        let by_prefix = self.by_prefix.map_err(|why| BodySolveError::Dependencies { body, why })?;
        let built = Built { crates: &self.slots, by_prefix, asked: Some(asked) };
        if built.of(body).is_some() {
            return Err(BodySolveError::Dependencies { body, why: "a dependency shares the body's crate prefix" });
        }
        Ok(built)
    }
}

/// Solves the blocks of one body `body` of the crate `c` (its crate solve held it:
/// [`CrateNames::bodies`]) as the BODY'S OWN (D189 step 4): its blocks are made as
/// [`make_blocks`] makes them, every macro call in them expanded here, and the cell core solves
/// them alone ([`crate::cells::solve_body_in`]): every module of the crate is answered from its
/// finished scope, every dependency from its record (`deps`). `input` and `source` are the
/// crate's input and its index for `sources`, as its crate solve had them. Nothing of the crate
/// is solved again; nothing here is kept but what is returned.
#[expect(clippy::too_many_arguments, reason = "one body's every input, named")]
pub fn solve_held_body<'a, S: SourceTexts<'a>>(
    c: &'a CrateNames<'a>,
    deps: &BodyDeps<'_, 'a>,
    input: &CrateInput<'a>,
    source: usize,
    body: HeldBody<'a>,
    sources: &S,
    prepares: &'a Prepares<'a>,
    alloc: Bump<'a>,
) -> Result<BodySolved<'a>, BodySolveError<'a>> {
    let tree = ReadTree::of(c, alloc).map_err(|error| BodySolveError::TreeRecord { body: body.src.key, error })?;
    solve_held_body_in(&tree, deps, input, source, body, sources, prepares, alloc)
}

/// A crate's module tree record read once (rule 74): the proof every held body's solve of the
/// crate takes ([`solve_held_body_in`]), so a crate of N held bodies decodes its record once,
/// not N times. It carries the crate's names it was read from, so a solve cannot be handed
/// another crate's tree.
pub struct ReadTree<'a> {
    names: &'a CrateNames<'a>,
    record: TreeRecord<'a>,
    /// The crate's files by path, made once: each body's solve finds them in place
    /// ([`FileSet::over`]) instead of indexing every file of its crate again.
    files: &'a FileIndex<'a>,
}

impl<'a> ReadTree<'a> {
    /// `c`'s tree record (`CrateNames::tree_record`), read and checked once, and its files'
    /// index by path.
    pub fn of(c: &'a CrateNames<'a>, bump: Bump<'a>) -> Result<ReadTree<'a>, crate::tree_record::TreeRecordError> {
        let alloc = bump.alloc();
        let mut files: FileIndex<'a> = HashMap::new_in(alloc);
        u32::try_from(c.files.len()).map_err(|_| TreeRecordError::TooLong { what: "crate files" })?;
        for (f, i) in c.files.iter().zip(0u32..) {
            f.index_physical(&mut files, i);
        }
        let files: &'a FileIndex<'a> = bump.alloc_val(files);
        Ok(ReadTree { names: c, record: TreeRecord::read(c.tree_record, alloc)?, files })
    }

    /// The crate whose record this is.
    pub fn names(&self) -> &'a CrateNames<'a> {
        self.names
    }
}

/// [`solve_held_body`] given its crate's tree record already read ([`ReadTree`]).
pub fn solve_held_body_in<'a, S: SourceTexts<'a>>(
    tree: &ReadTree<'a>,
    deps: &BodyDeps<'_, 'a>,
    input: &CrateInput<'a>,
    source: usize,
    body: HeldBody<'a>,
    sources: &S,
    prepares: &'a Prepares<'a>,
    alloc: Bump<'a>,
) -> Result<BodySolved<'a>, BodySolveError<'a>> {
    solve_held_body_scratch(tree, deps, input, source, body, sources, prepares, &crate::task::Scratch::kept, alloc)
}

/// [`solve_held_body_in`] with the cell core's working memory in the driver's scratch `hook`
/// (crate::task::Scratch::run; cells/body.rs `solve_body_in` says what it holds): what a pass
/// over all of a crate's held bodies calls, so one body's work is gone before the next body's
/// starts (the block-scopes differential, crate_scope.rs).
pub fn solve_held_body_scratch<'a, S: SourceTexts<'a>>(
    tree: &ReadTree<'a>,
    deps: &BodyDeps<'_, 'a>,
    input: &CrateInput<'a>,
    source: usize,
    body: HeldBody<'a>,
    sources: &S,
    prepares: &'a Prepares<'a>,
    hook: crate::task::ScratchHook<'_>,
    bump: Bump<'a>,
) -> Result<BodySolved<'a>, BodySolveError<'a>> {
    let alloc = bump.alloc();
    let c = tree.names;
    let at = body.src.key;
    // Every walked module's place and `mod` lines, read from the record (no module's
    // declarations are cloned for a body).
    let record = &tree.record;
    let asked = crate::asked::Asked::new_in(bump);
    let built = deps.built(at, &asked)?;
    let kept = crate::expansions::KeptExpansions::none(alloc);
    let no_decls: HashMap<ItemKey, (ModuleInfo<&'a str>, Guarded<'a, DeclsBuilder<'a, &'a str>>), Alloc<'a>> = HashMap::new_in(alloc);
    // The crate's files in place, indexed once per crate (`ReadTree::files`); the planted
    // control (`ReachPlant::WholeTree`) copies and indexes every one for each body, as before.
    let whole_tree = sources.reach_plant() == ReachPlant::WholeTree;
    let files = if whole_tree {
        let mut files = FileSet::new_in(alloc);
        for &f in c.files.iter() {
            files.add(f).map_err(|error| BodySolveError::TreeRecord { body: at, error })?;
        }
        files
    } else {
        FileSet::over(&c.files[..], tree.files, alloc)
    };
    let listed = if input.implicit.proc_macro {
        sources
            .proc_exports(source)
            .map_err(|why| BodySolveError::ProcExports { body: at, krate: input.name, why })?
            .is_some()
    } else {
        false
    };
    let run = Run::new_in(files, prepares, alloc);
    let base = Base {
        index: source,
        key: c.key,
        library_keys: deps.library_keys.as_ref().unwrap_or(&c.library_keys),
        edition: c.edition,
        blaze_edition: c.implicit.std.blaze_edition(),
        defaults: edition::default_extensions_for_path(input.root, c.implicit.std.default_extensions()),
        shown_from: input.shown_from,
        #[cfg(feature = "build-script")]
        script: input.script,
        cfg: &c.cfg,
        tree: &c.tree,
        both_files: None,
        tables: &c.tables,
        #[cfg(feature = "records")]
        record_macros: None,
        decls: &no_decls,
        root: &c.crate_root.0,
        record: Some(record),
        built: &built,
        sources,
        listed,
        proc_macro: false,
        kept: &kept,
        blocks: BlocksAt::Body,
        made_before: Some(&c.made),
        alloc,
        bump,
    };
    let macros_read: core::cell::RefCell<GuardedVec<'a, (ItemKey, ContentId)>> = core::cell::RefCell::new(GuardedVec::new_in(alloc));
    let (scopes, made_outside, outermost, modules, enums) = {
        let mark = |_: crate::task::Stage| {};
        let part = |_: ExpandPart, _: &str, _: usize| {};
        let seen = |_: ItemKey, _: &str| {};
        let scratch = |_: &mut dyn FnMut(Arena<'_>)| crate::task::Scratch::Kept;
        let cx = FillCx { base: &base, run: &run, facts: Facts { base: &base, run: &run }, mark: &mark, part: &part, seen: &seen, scratch: &scratch };
        make_blocks(&base, &run, core::slice::from_ref(&body.src), BlockSource::of(body.writer), alloc, None, None::<(&crate::task::Serial, Bump<'_>)>);
        let mut outermost: GuardedVec<'a, ItemKey> = GuardedVec::new_in(alloc);
        run.block_places.for_each_entry(|&k, &p| {
            if p == body.src.place {
                outermost.push(k);
            }
        });
        outermost.sort_unstable();
        // A `macro_rules!` walk out of an outermost block reads the body's module's sequence
        // before the body's place; with no count of that place, a walk out is refused.
        let mut cuts: GuardedVec<'a, (ItemKey, u32)> = GuardedVec::new_in(alloc);
        if let Some(len) = body.cut {
            cuts.extend(outermost.iter().map(|&k| (k, len)));
        }
        // The made modules the body's module is in (an expansion's module): loaded beside the
        // blocks so each block's parent is a module of the solve, answered from its scope.
        let mut chain_made: GuardedVec<'a, ItemKey> = GuardedVec::new_in(alloc);
        if let Some(chain) = c.chains.get(&body.src.module) {
            chain_made.extend(chain.iter().copied().filter(|k| c.made.contains_key(k)));
        }
        let made = |out: &mut GuardedVec<'a, ItemKey>| run.append_made(&chain_made, out);
        let own = |k: ItemKey| run.made.contains_key(shard_of_item_key(k), &k);
        let places = |m: ItemKey| run.block_places.get_copied(shard_of_item_key(m), &m);
        let expand = |call: ItemKey, def: Def| {
            if prefix(def.key) == c.key.prefix() {
                if let Some(src) = c.tables.macros.get(&def.key) {
                    macros_read.borrow_mut().push((def.key, crate::asked::macro_digest(Some(*src))));
                }
            }
            cx.expand_call(call, def, None::<(&crate::task::Serial, Bump<'_>)>);
        };
        let enums = crate::cells::LoggedEnums::new(&cx.facts, alloc);
        let placed = match sources.reach_plant() {
            ReachPlant::None | ReachPlant::WholeTree => Some(&c.chains),
            ReachPlant::Unplaced => None,
        };
        let finished = crate::cells::FinishedScopes::new(&c.done, placed, alloc);
        // The body's module and its ancestors: the modules the solve makes at its load (every
        // other module of the crate when a lookup reaches it, cells/body.rs `solve_body_in`).
        // From the root down to the first made module the body is in: that one and what is
        // under it come in round 1 (`made`, their subtrees), as their texts are the expansions'
        // (no `mod` line of the tree names them).
        let mut chain: GuardedVec<'a, ItemKey> = GuardedVec::new_in(alloc);
        if let Some(up) = c.chains.get(&body.src.module) {
            chain.extend(up.iter().rev().copied().take_while(|k| !c.made.contains_key(k)));
        }
        // The crate's own standard prelude (core's, std's) is read as one of its modules.
        let prelude: &[ItemKey] = c.crate_root.0.head.prelude.and_then(|p| c.chains.get(&p)).map(|up| &up[..]).unwrap_or(&[]);
        let solved = crate::task::Scratch::run(hook, Arena::of(bump), |work: Arena<'_>| {
            let sites = |out: &mut GuardedVec<'_, BodySite>| out.extend_from_slice(run.body_sites.lock().as_slice());
            let tree = crate::cells::BodyTree { made: &made, members: &own, places: &places, sites: &sites, cuts: &cuts, chain: &chain[..], prelude, whole_tree };
            crate::cells::solve_body_in(&cx.facts, &built, &enums, &finished, c.root, tree, &expand, work.alloc(), alloc)
        })
        .map_err(|error| BodySolveError::Cells { body: at, error })?;
        (solved.scopes, solved.made_outside, outermost, finished.read(), enums.read())
    };
    let mut macros = macros_read.into_inner();
    macros.sort_unstable();
    macros.dedup();
    let questions = asked.take();
    let deps = crate::asked::encode(c.key, &[], &questions, alloc);
    if deps.is_empty() {
        return Err(BodySolveError::Dependencies { body: at, why: "dependency read list exceeds the record format" });
    }
    let Run {
        files: _,
        tables,
        expansions,
        made,
        made_keys: _,
        notes,
        block_places: _,
        body_sites: _,
        held: _,
        prepares: _,
        shadowed_macros: _,
        shadowed_init: _,
    } = run;
    let mut notes = with alloc = alloc { notes.into_vec() };
    with alloc = alloc { stable_order(notes.as_mut_slice(), |a, b| note_sort_key(a).cmp(&note_sort_key(b))); }
    let made = made.into_map(alloc);
    let chains = module_chains(made.iter().map(|(&key, m)| (key, m.info.parent)), |k| c.chains.get(&k).map(|v| v.as_slice()), bump)
        .map_err(|error| BodySolveError::Cells { body: at, error })?;
    Ok(BodySolved {
        scopes,
        made_outside,
        made,
        chains,
        outermost,
        tables: tables.into_tables(Tables::new_in(alloc)),
        expansions: expansions.into_map(alloc),
        notes,
        reads: BodyReads { modules, enums, macros, deps },
    })
}

/// Sans-IO host providing crate-level finished metadata for solving a held body's block scopes
/// (D189 Step 2). Implemented both by [`CrateNamesHost`] (in-memory differential oracle) and
/// [`RecordHost`] (persisted `NamesRecord` + `ItemsRecord` + `TreeRecord` without `CrateNames`).
pub trait BodySolveHost<'a> {
    fn crate_key(&self) -> CrateItemKey;
    fn root_module(&self) -> ItemKey;
    fn edition(&self) -> Edition;
    fn file_at(&self, index: u32) -> Option<&'a SourceFile<'a>>;
    fn chain_of(&self, module: ItemKey) -> Option<&'a [ItemKey]>;
    fn has_scope(&self, module: ItemKey) -> bool;
}

/// In-memory [`BodySolveHost`] adapter over a solved [`CrateNames`] (preserves the
/// `--block-scopes=bodies` differential oracle unchanged).
#[derive(Clone, Copy)]
pub struct CrateNamesHost<'a>(pub &'a CrateNames<'a>);

impl<'a> BodySolveHost<'a> for CrateNamesHost<'a> {
    fn crate_key(&self) -> CrateItemKey {
        self.0.key
    }

    fn root_module(&self) -> ItemKey {
        self.0.root
    }

    fn edition(&self) -> Edition {
        self.0.edition
    }

    fn file_at(&self, index: u32) -> Option<&'a SourceFile<'a>> {
        usize::try_from(index).ok().and_then(|i| self.0.files.get(i).copied())
    }

    fn chain_of(&self, module: ItemKey) -> Option<&'a [ItemKey]> {
        self.0.chains.get(&module).map(|c| c.as_slice())
    }

    fn has_scope(&self, module: ItemKey) -> bool {
        self.0.done.contains_key(&module)
    }
}

/// A kept expansion's text and the two independently stored origin parts.
#[derive(Clone, Copy)]
#[cfg(feature = "records")]
pub struct ExpansionSlice<'a> {
    pub text: &'a str,
    pub origins: Option<(&'a [u8], &'a [u8])>,
}

/// Reads the expansions of the crate whose records are passed to [`RecordHost::new`].
#[cfg(feature = "records")]
pub trait ExpansionSlices<'a> {
    fn expansion(&self, call: ItemKey) -> Option<ExpansionSlice<'a>>;

    fn try_expansion(&self, call: ItemKey) -> Result<Option<ExpansionSlice<'a>>, crate::expansion_origins::OriginsError> {
        Ok(self.expansion(call))
    }
}

#[cfg(feature = "records")]
impl<'a> ExpansionSlices<'a> for CrateNames<'a> {
    fn expansion(&self, call: ItemKey) -> Option<ExpansionSlice<'a>> {
        match self.try_expansion(call) {
            Ok(slice) => slice,
            Err(_) => None,
        }
    }

    fn try_expansion(&self, call: ItemKey) -> Result<Option<ExpansionSlice<'a>>, crate::expansion_origins::OriginsError> {
        let Some(made) = self.expansions.get(&call).and_then(|entry| entry.made) else {
            return Ok(None);
        };
        // As in the record writer, only rewritten or unplaced text may omit its origins.
        // Corrupt origins invalidate the entire slice.
        let parts = crate::expansion_origins::stored_parts(made.origins)?;
        Ok(Some(ExpansionSlice { text: made.text, origins: (!parts.0.is_empty()).then_some(parts) }))
    }
}

/// Persisted-record [`BodySolveHost`] backed by `NamesRecord`, `ItemsRecord`, `TreeRecord`
/// (`BZMT` v5), file texts, and expansion texts — enabling [`solve_held_body_from_records`]
/// without retaining [`CrateNames`] in memory (D189 Step 2).
#[cfg(feature = "records")]
pub struct RecordHost<'a> {
    pub names: crate::names_record::NamesRecord<'a>,
    pub items: crate::items_record::ItemsRecord<'a>,
    pub tree: TreeRecord<'a>,
    expansions: &'a dyn ExpansionSlices<'a>,
    expansion_reads: core::cell::RefCell<HashMap<ItemKey, ExpansionSlice<'a>, Alloc<'a>>>,
    pub(crate) files: &'a [&'a SourceFile<'a>],
    file_index: &'a FileIndex<'a>,
}

#[cfg(feature = "records")]
impl<'a> RecordHost<'a> {
    /// Opens a [`RecordHost`] borrowing the path index of [`record_files_from_text`].
    /// The owned items view gives macro reads a private expansion memo.
    pub fn new(
        names: crate::names_record::NamesRecord<'a>,
        items: crate::items_record::ItemsRecord<'a>,
        tree_bytes: &'a [u8],
        expansions: &'a dyn ExpansionSlices<'a>,
        files: &'a [&'a SourceFile<'a>],
        bump: Bump<'a>,
    ) -> Result<RecordHost<'a>, crate::tree_record::TreeRecordError> {
        let alloc = bump.alloc();
        let record = TreeRecord::read(tree_bytes, alloc)?;
        // The three records are verified separately. Bind them before taking macro
        // policy from items and the block resolver's recursion limit from names.
        let stored = CrateRootView::read(aligned_ref(record.crate_root, bump))
            .map_err(|_| TreeRecordError::Malformed { what: "held body tree crate root" })?;
        let tree = stored.head();
        let root = names.crate_root();
        let solved = root.head();
        if items.key() != names.key() || tree.krate != names.key() || solved.krate != names.key()
            || items.root_module() != names.root_module() || tree.root_module != names.root_module()
            || solved.root_module != names.root_module()
            || record.modules.first().map(|m| m.key) != Some(names.root_module())
        {
            return Err(TreeRecordError::Malformed { what: "held body crate or root module mismatch" });
        }
        if tree.edition != items.edition() || solved.edition != items.edition() {
            return Err(TreeRecordError::Malformed { what: "held body edition mismatch" });
        }
        if tree.recursion_limit != record.recursion_limit || solved.recursion_limit != record.recursion_limit {
            return Err(TreeRecordError::Malformed { what: "held body recursion limit mismatch" });
        }
        let file_index = record_paths(files, bump)?;
        let expansion_reads = core::cell::RefCell::new(HashMap::new_in(alloc));
        Ok(RecordHost { names, items, tree: record, expansions, expansion_reads, files, file_index })
    }

    fn expansion_at(&self, call: ItemKey) -> Result<Option<ExpansionSlice<'a>>, crate::expansion_origins::OriginsError> {
        if let Some(&read) = self.expansion_reads.borrow().get(&call) {
            return Ok(Some(read));
        }
        // Legacy readers can report a transient load failure as absence.
        let Some(read) = self.expansions.try_expansion(call)? else {
            return Ok(None);
        };
        self.expansion_reads.borrow_mut().insert(call, read);
        Ok(Some(read))
    }

    fn read_text(&self, of: crate::items_record::TextOf<'_>) -> Result<Option<&'a str>, crate::expansion_origins::OriginsError> {
        Ok(match of {
            crate::items_record::TextOf::File { index, .. } => self.file_at(index).map(|f| f.text),
            crate::items_record::TextOf::Expansion { call } => self.expansion_at(call)?.map(|e| e.text),
        })
    }

    pub(crate) fn held_source(
        &self,
        row: crate::held_bodies_record::HeldBodyRow<'_>,
    ) -> Result<(&'a str, Option<ExpansionSlice<'a>>), BodySolveError<'a>> {
        use crate::held_bodies_record::HeldBodySource;
        let missing = |why| BodySolveError::HeldBodySource { body: row.key, why };
        let (source, expansion) = match row.source {
            HeldBodySource::File(index) => {
                let file = self.file_at(index).ok_or_else(|| missing("file index out of range"))?;
                (file.text, None)
            }
            HeldBodySource::Expansion(call) => {
                let expansion = self.expansion_at(call)
                    .map_err(|error| BodySolveError::Origins { body: row.key, error })?
                    .ok_or_else(|| missing("expansion record missing"))?;
                (expansion.text, Some(expansion))
            }
        };
        let text = row.slice_text(source).ok_or_else(|| missing("body slice out of bounds or invalid UTF-8"))?;
        Ok((text, expansion))
    }
}

#[cfg(feature = "records")]
impl<'a> BodySolveHost<'a> for RecordHost<'a> {
    fn crate_key(&self) -> CrateItemKey {
        self.names.key()
    }

    fn root_module(&self) -> ItemKey {
        self.names.root_module()
    }

    fn edition(&self) -> Edition {
        self.items.edition()
    }

    fn file_at(&self, index: u32) -> Option<&'a SourceFile<'a>> {
        usize::try_from(index).ok().and_then(|i| self.files.get(i).copied())
    }

    fn chain_of(&self, module: ItemKey) -> Option<&'a [ItemKey]> {
        self.names.chain(module)
    }

    fn has_scope(&self, module: ItemKey) -> bool {
        self.names.scope(module).is_some()
    }
}

/// Enum lookup backed by `run.tables.enums` (newly expanded in this body) + `NamesRecord::variants`
/// (persisted crate enums, zero decode).
#[cfg(feature = "records")]
struct RecordEnumNames<'r, 'a, 'rp, 'p> {
    names: crate::names_record::NamesRecord<'a>,
    run: &'r Run<'a, 'rp, 'p>,
}

#[cfg(feature = "records")]
impl<'a> crate::cells::EnumNames<&'a str> for RecordEnumNames<'_, 'a, '_, '_> {
    fn holds(&self, of: ItemKey) -> bool {
        self.run.tables.contains_enum(of) || self.names.variants(of).is_some()
    }

    fn variant(&self, of: ItemKey, ns: Namespace, name: &'a str) -> crate::cells::DepAnswer {
        if let Some(ans) = self.run.tables.with_enum(of, |v| match variant_answer(v.iter().copied(), ns, name) {
            NameAnswer::Found { def, vis, .. } => crate::cells::DepAnswer::Found(def, vis),
            NameAnswer::Absent => crate::cells::DepAnswer::NotFound,
        }) {
            return ans;
        }
        match self.names.variants(of) {
            Some(v) => match variant_answer(v.iter(), ns, name) {
                NameAnswer::Found { def, vis, .. } => crate::cells::DepAnswer::Found(def, vis),
                NameAnswer::Absent => crate::cells::DepAnswer::NotFound,
            },
            None => crate::cells::DepAnswer::Unknown,
        }
    }
}

/// The source environment for a record-backed solve. Its cfg, prelude, and edition come from
/// the records, and its dependencies are supplied separately as [`BodyDeps`].
#[derive(Clone, Copy)]
#[cfg(feature = "records")]
pub struct RecordBodyInput<'a> {
    pub name: &'a str,
    pub shown_from: &'a str,
    pub proc_macro: bool,
    #[cfg(feature = "build-script")]
    pub script: Option<OutputsRef<'a>>,
}

#[cfg(feature = "records")]
impl<'a> From<CrateInput<'a>> for RecordBodyInput<'a> {
    fn from(input: CrateInput<'a>) -> Self {
        Self {
            name: input.name,
            shown_from: input.shown_from,
            proc_macro: input.implicit.proc_macro,
            #[cfg(feature = "build-script")]
            script: input.script,
        }
    }
}

/// Solves one held body's block scopes directly from persisted records ([`RecordHost`] +
/// [`crate::held_bodies_record::HeldBodyRow`]) without keeping [`CrateNames`] in memory
/// (D189 Step 2). Produces scopes, impls, locals, and read lists identical to
/// [`solve_held_body_scratch`].
#[expect(clippy::too_many_arguments, reason = "record-backed held body solve inputs, each named")]
#[cfg(feature = "records")]
pub fn solve_held_body_from_records<'a, S: SourceTexts<'a>>(
    host: &RecordHost<'a>,
    row: crate::held_bodies_record::HeldBodyRow<'a>,
    deps: &BodyDeps<'_, 'a>,
    input: RecordBodyInput<'a>,
    source: usize,
    sources: &S,
    prepares: &'a Prepares<'a>,
    hook: crate::task::ScratchHook<'_>,
    bump: Bump<'a>,
) -> Result<BodySolved<'a>, BodySolveError<'a>> {
    let alloc = bump.alloc();
    let at = row.key;
    let krate_key = host.names.key();
    let root_module = host.names.root_module();
    let edition = host.items.edition();

    // Reconstruct the body's `BodySrc` and optional owning `ExpansionText` from the row's
    // zero-copy coordinates.
    let (body_text, expansion) = host.held_source(row)?;
    let origins = expansion.and_then(|e| e.origins.filter(|(call, _)| !call.is_empty()).map(|parts| (e.text, parts)));
    let (call_part, marks) = match origins {
        Some((text, (call, column))) => {
            let view = crate::expansion_origins::OriginsView::open_parts(call, column)
                .map_err(|error| BodySolveError::Origins { body: at, error })?;
            (Some(call), Some(crate::crate_roots::TextMarks { text, column: view.column }))
        }
        None => (None, None),
    };

    // A record can map the include expansion and its file at different addresses.
    // Verify only this body's range, keeping the expansion slice for its marks.
    let copied_file = expansion.and_then(|_| {
        let file = host.file_at(row.loc_file)?;
        let start = u32_to_usize(row.loc_offset);
        let end = start.checked_add(body_text.len())?;
        (file.text.get(start..end) == Some(body_text)).then_some(row.loc_file)
    });
    let body_src = crate::task::BodySrc {
        key: row.key,
        module: row.module,
        text: body_text,
        loc: Loc { file: row.loc_file, offset: row.loc_offset },
        written: row.written,
        included_dir: row.included_dir,
        depth: row.depth,
        place: (row.place_owner, row.place_ord),
        marks,
        tokens: None,
    };

    // Reconstruct lightweight `Tree`, `Cfg`, `CrateRootBuilder`, and
    // any ancestor `made_before` modules from the persisted records.
    let n_mods = host.tree.modules.len();
    let mut tree = Tree {
        modules: GuardedVec::with_capacity_in(n_mods, alloc),
        by_key: HashMap::with_capacity_in(n_mods, alloc),
        notes: GuardedVec::new_in(alloc),
        missing: GuardedVec::new_in(alloc),
    };
    for (i, m) in host.tree.modules.iter().enumerate() {
        let file = host.file_index.get(m.file).copied().unwrap_or(u32::MAX);
        tree.by_key.insert(m.key, i);
        tree.modules.push(crate::task::Module {
            key: m.key,
            parent: m.parent.and_then(|p| usize::try_from(p).ok()),
            name: m.name,
            file,
            item: m.item.map(ItemIndex),
            dir: GuardedString::from_str_in(m.dir, alloc),
            path_dir: GuardedString::from_str_in(m.path_dir, alloc),
            no_implicit_prelude: m.no_implicit_prelude,
            macro_use: m.macro_use,
            path: GuardedString::from_str_in(m.path, alloc),
        });
    }

    let atoms = host.items.cfg_atoms().map_err(|error| BodySolveError::Items { body: at, error })?;
    let root_view = host.names.crate_root();
    let cfg = Cfg::from_atoms(atoms, alloc)
        .with_blaze_edition(host.items.std_is().blaze_edition())
        .with_cfg_version(root_view.has_feature("cfg_version"));
    let crate_root = with alloc = alloc { guard(CrateRootBuilder::from(&root_view), alloc) };

    let base_tables = Tables::with_by_place_in(alloc, false);
    let record_macros = RecordMacros { host, body: at, error: core::cell::RefCell::new(None) };

    let mut made_before: HashMap<ItemKey, MadeModule<'a>, Alloc<'a>> = HashMap::new_in(alloc);
    let mut chain_made: GuardedVec<'a, ItemKey> = GuardedVec::new_in(alloc);
    if let Some(up) = host.names.chain(row.module) {
        let mut in_body = false;
        for &m in up.iter().rev() {
            if !tree.by_key.contains_key(&m) {
                chain_made.push(m);
                let mod_row = host.items.module(m).map_err(|error| BodySolveError::Items { body: at, error })?
                    .ok_or(BodySolveError::HeldBodySource { body: at, why: "made ancestor missing from items" })?;
                if mod_row.origin.is_block() != host.names.anonymous(m) {
                    return Err(BodySolveError::HeldBodySource { body: at, why: "made ancestor origin differs between items and names" });
                }
                let path = mod_row.path.ok_or(BodySolveError::HeldBodySource { body: at, why: "made ancestor missing its path" })?;
                let name = path.rsplit("::").next().filter(|s| !s.is_empty());
                let parent = mod_row.parent;
                let info = ModuleInfo {
                    krate: krate_key,
                    parent,
                    name,
                    no_implicit_prelude: host.names.no_implicit_prelude_here(m),
                };
                in_body |= mod_row.origin.is_block();
                made_before.insert(
                    m,
                    MadeModule {
                        origin: mod_row.origin,
                        info,
                        decls: guard(DeclsBuilder::new(), alloc),
                        in_body,
                        path,
                        dir: "",
                        path_dir: "",
                        at: At::File(row.loc_file),
                        item: None,
                    },
                );
            }
        }
    }
    chain_made.reverse();

    let asked = crate::asked::Asked::new_in(bump);
    let built = deps.built(at, &asked)?;
    let kept = crate::expansions::KeptExpansions::none(alloc);
    let no_decls: HashMap<ItemKey, (ModuleInfo<&'a str>, Guarded<'a, DeclsBuilder<'a, &'a str>>), Alloc<'a>> = HashMap::new_in(alloc);
    let whole_tree = sources.reach_plant() == ReachPlant::WholeTree;
    let files = if whole_tree {
        let mut files = FileSet::new_in(alloc);
        for &f in host.files.iter() {
            files.add(f).map_err(|error| BodySolveError::TreeRecord { body: at, error })?;
        }
        files
    } else {
        FileSet::over(host.files, host.file_index, alloc)
    };
    let listed = if input.proc_macro {
        sources
            .proc_exports(source)
            .map_err(|why| BodySolveError::ProcExports { body: at, krate: input.name, why })?
            .is_some()
    } else {
        false
    };
    let run = Run::new_in(files, prepares, alloc);
    let defaults = {
        let base_ext = host.items.std_is().default_extensions();
        match host.files.first() {
            Some(root) => edition::default_extensions_for_path(root.path, base_ext),
            None => base_ext,
        }
    };
    let base = Base {
        index: source,
        key: krate_key,
        // Dependency records alone carry no trusted sysroot slots.
        library_keys: deps.library_keys.as_ref().unwrap_or(&[None; 4]),
        edition,
        blaze_edition: host.items.std_is().blaze_edition(),
        defaults,
        shown_from: input.shown_from,
        #[cfg(feature = "build-script")]
        script: input.script,
        cfg: &cfg,
        tree: &tree,
        both_files: None,
        tables: &base_tables,
        record_macros: Some(&record_macros),
        decls: &no_decls,
        root: &crate_root.0,
        record: Some(&host.tree),
        built: &built,
        sources,
        listed,
        proc_macro: false,
        kept: &kept,
        blocks: BlocksAt::Body,
        made_before: Some(&made_before),
        alloc,
        bump,
    };
    let macros_read: core::cell::RefCell<GuardedVec<'a, (ItemKey, ContentId)>> = core::cell::RefCell::new(GuardedVec::new_in(alloc));
    let (scopes, made_outside, outermost, modules, enums) = {
        let mark = |_: crate::task::Stage| {};
        let part = |_: ExpandPart, _: &str, _: usize| {};
        let seen = |_: ItemKey, _: &str| {};
        let scratch = |_: &mut dyn FnMut(Arena<'_>)| crate::task::Scratch::Kept;
        let cx = FillCx { base: &base, run: &run, facts: Facts { base: &base, run: &run }, mark: &mark, part: &part, seen: &seen, scratch: &scratch };
        let writer = BlockSource { call_part: call_part.map(Ok), copied_file };
        make_blocks(&base, &run, core::slice::from_ref(&body_src), writer, alloc, None, None::<(&crate::task::Serial, _)>);
        let mut outermost: GuardedVec<'a, ItemKey> = GuardedVec::new_in(alloc);
        run.block_places.for_each_entry(|&k, &p| {
            if p == body_src.place {
                outermost.push(k);
            }
        });
        outermost.sort_unstable();
        let mut cuts: GuardedVec<'a, (ItemKey, u32)> = GuardedVec::new_in(alloc);
        if let Some(len) = row.cut {
            cuts.extend(outermost.iter().map(|&k| (k, len)));
        }
        let made = |out: &mut GuardedVec<'a, ItemKey>| run.append_made(&chain_made, out);
        let own = |k: ItemKey| run.made.contains_key(shard_of_item_key(k), &k);
        let places = |m: ItemKey| run.block_places.get_copied(shard_of_item_key(m), &m);
        let expand = |call: ItemKey, def: Def| {
            if prefix(def.key) == krate_key.prefix() && run.tables.get_macro(def.key).is_none() {
                if let Some(src) = base.own_macro(def.key) {
                    macros_read.borrow_mut().push((def.key, crate::asked::macro_digest(Some(src))));
                }
            }
            cx.expand_call(call, def, None::<(&crate::task::Serial, Bump<'_>)>);
        };
        let record_enums = RecordEnumNames { names: host.names, run: &run };
        let enums = crate::cells::LoggedEnums::new(&record_enums, alloc);
        let finished = crate::cells::RecordFinishedScopes::new(host.names, alloc);
        let mut chain: GuardedVec<'a, ItemKey> = GuardedVec::new_in(alloc);
        if let Some(up) = host.names.chain(row.module) {
            chain.extend(up.iter().rev().copied().take_while(|k| !made_before.contains_key(k)));
        }
        let prelude: &[ItemKey] = crate_root.0.head.prelude.and_then(|p| host.names.chain(p)).unwrap_or(&[]);
        let solved = crate::task::Scratch::run(hook, Arena::of(bump), |work: Arena<'_>| {
            let sites = |out: &mut GuardedVec<'_, BodySite>| out.extend_from_slice(run.body_sites.lock().as_slice());
            let btree = crate::cells::BodyTree { made: &made, members: &own, places: &places, sites: &sites, cuts: &cuts, chain: &chain[..], prelude, whole_tree };
            crate::cells::solve_body_in(&cx.facts, &built, &enums, &finished, root_module, btree, &expand, work.alloc(), alloc)
        });
        if let Some(error) = record_macros.error.borrow_mut().take() {
            return Err(error);
        }
        let solved = solved.map_err(|error| BodySolveError::Cells { body: at, error })?;
        (solved.scopes, solved.made_outside, outermost, finished.read(), enums.read())
    };
    let mut macros = macros_read.into_inner();
    macros.sort_unstable();
    macros.dedup();
    let questions = asked.take();
    let deps = crate::asked::encode(krate_key, &[], &questions, alloc);
    if deps.is_empty() {
        return Err(BodySolveError::Dependencies { body: at, why: "dependency read list exceeds the record format" });
    }
    let Run {
        files: _,
        tables,
        expansions,
        made,
        made_keys: _,
        notes,
        block_places: _,
        body_sites: _,
        held: _,
        prepares: _,
        shadowed_macros: _,
        shadowed_init: _,
    } = run;
    let mut notes = with alloc = alloc { notes.into_vec() };
    with alloc = alloc { stable_order(notes.as_mut_slice(), |a, b| note_sort_key(a).cmp(&note_sort_key(b))); }
    let made = made.into_map(alloc);
    let chains = module_chains(made.iter().map(|(&key, m)| (key, m.info.parent)), |k| host.names.chain(k), bump)
        .map_err(|error| BodySolveError::Cells { body: at, error })?;
    Ok(BodySolved {
        scopes,
        made_outside,
        made,
        chains,
        outermost,
        tables: tables.into_tables(Tables::new_in(alloc)),
        expansions: expansions.into_map(alloc),
        notes,
        reads: BodyReads { modules, enums, macros, deps },
    })
}

/// What a crate's names are solved over: the files read, the module tree, the modules lowered,
/// and the crate root's record before the cells run.
struct Prepared<'a> {
    set: FileSet<'a>,
    tree: Tree<'a, 'a>,
    low: Lowering<'a>,
    listed: Option<&'a [ProcExport<'a>]>,
    root_attrs: RootAttrs,
    /// The crate root's `CrateRoot` record, aligned.
    root_bytes: &'a [u8],
    /// The module tree record handed in (its bytes, read); `None`: it is written from the walk.
    record: Option<(&'a [u8], TreeRecord<'a>)>,
    /// Whether the crate root enables `#![feature(cfg_version)]`.
    cfg_version: bool,
}

/// Module `i`'s place, as its `ModuleDecls` record's head holds it.
fn module_info<'a>(krate: CrateItemKey, tree: &Tree<'a, 'a>, i: usize) -> Option<(ItemKey, ModuleInfo<&'a str>)> {
    let m = tree.modules.get(i)?;
    let parent = match m.parent {
        Some(p) => Some(tree.modules.get(p)?.key),
        None => None,
    };
    Some((m.key, ModuleInfo { krate, parent, name: m.name, no_implicit_prelude: m.no_implicit_prelude }))
}

/// The files read from the root, each the walk names, until it names no file not read; every
/// module lowered; the crate root made.
fn walked_files<'a, S: SourceTexts<'a>, P: Par>(
    graph: &CrateGraph<'a, &'a str>,
    input: &CrateInput<'a>,
    id: CrateId,
    index: usize,
    edition: Edition,
    cfg: &Cfg<'a, 'a>,
    built: &Built<'_, 'a>,
    sources: &S,
    inventory: Option<&'a [&'a str]>,
    par: &P,
    opts: &ResolveOpts<'a>,
    notes: &mut GuardedVec<'a, NamesNote<'a>>,
    bump: Bump<'a>,
) -> Result<Prepared<'a>, NamesError<'a>> {
    let alloc = bump.alloc();
    par.stage(crate::task::Stage::Files);
    let unread = |error| NamesError::SourceUnread { krate: input.name, error };
    let root_text = sources.source(index, input.root).known().map_err(unread)?.ok_or(NamesError::RootNotRead { krate: input.name, path: input.root })?;
    let mut set = FileSet::new_in(alloc);
    let defaults = edition::default_extensions_for_path(input.root, input.implicit.std.default_extensions());
    let mut root_outlines = GuardedVec::<Outline<'a>>::with_capacity_in(1, alloc);
    par.outline_files(input.name, &[(input.root, root_text)], edition, defaults, alloc, &mut root_outlines)?;
    if root_outlines.len() != 1 {
        return Err(NamesError::OutlineCount { krate: input.name, files: 1, outlines: root_outlines.len() });
    }
    let root_outline = root_outlines
        .pop()
        .ok_or(NamesError::OutlineCount { krate: input.name, files: 1, outlines: 0 })?;
    let root_file = set.add(file_of(input.root, root_text, root_outline, input.shown_from, bump))
        .map_err(|error| NamesError::TreeRecord { krate: input.name, error })?;
    let cfg_version = file_enables_feature(cfg, &set.at(u32_to_usize(root_file)).outline, root_text, "cfg_version", alloc);
    let cfg_with_version = if cfg_version {
        Some(cfg.clone().with_cfg_version(true))
    } else {
        None
    };
    let cfg = cfg_with_version.as_ref().unwrap_or(cfg);
    let root_dir = containing_dir(input.root);
    let mut dirs = inventory.map(|paths| crate::dir_modules::DirWalk::new(root_dir, paths, bump));
    let mut tried = guard(Set::<&'a str>::new(), alloc);
    let mut walked = None;
    for _ in 0..MOST_WALKS {
        par.names_part(crate::task::NamesPart::Walk);
        if let Some(dirs) = &mut dirs {
            dirs.begin_walk();
        }
        let tree = walk_with_dirs(&set, cfg, input.key, input.name, root_file, root_dir, edition, bump, dirs.as_mut());
        // A later module can reserve a sibling or ancestor's candidate. Rebuild
        // those edges before probing any files from the provisional walk.
        use crate::dir_modules::ClaimStatus;
        let claims = dirs.as_mut().map(|dirs| dirs.stabilize());
        if matches!(claims, Some(ClaimStatus::Changed)) {
            continue;
        }
        par.names_part(crate::task::NamesPart::Outline);
        let previous_len = set.files.len();
        let read = with alloc = alloc {
            let mut read = guard(Vec::new(), alloc);
            if let Some(dirs) = &mut dirs {
                for (target, source) in dirs.pending.iter() {
                    let path = keep(target, bump);
                    if source.is_none() {
                        let empty = outline_with_defaults("", edition, Bodies::Skipped, defaults, alloc);
                        let directory = file_of(path, "", empty, input.shown_from, bump);
                        directory.kind = SourceKind::Directory;
                        let id = set.add(directory)
                            .map_err(|error| NamesError::TreeRecord { krate: input.name, error })?;
                        dirs.synthetic.insert(path, id);
                        continue;
                    }
                    if !tried.0.insert(path) {
                        return Err(unread(Unread { path, why: &"inventory path already probed but absent" }));
                    }
                    let text = sources.source(index, path).known().map_err(unread)?
                        .ok_or_else(|| unread(Unread { path, why: &"inventory file missing" }))?;
                    read.0.push((path, text));
                }
            }
            for path in tree.missing.iter() {
                if set.find(path).is_some() || tried.0.contains(path.as_str()) {
                    continue;
                }
                let path = keep(path, bump);
                tried.0.insert(path);
                if let Some(text) = sources.source(index, path).known().map_err(unread)? {
                    read.0.push((path, text));
                }
            }
            read
        };
        let read = read.0.as_slice();
        if read.is_empty() {
            if set.files.len() != previous_len {
                continue;
            }
            // A still-unread module may break a provisional cycle by
            // independently claiming one participant.
            if matches!(claims, Some(ClaimStatus::Cycle)) {
                return Err(NamesError::ClaimCycle { krate: input.name });
            }
            walked = Some(tree);
            break;
        }
        let mut outlines = GuardedVec::<Outline<'a>>::with_capacity_in(read.len(), alloc);
        par.outline_files(input.name, read, edition, defaults, alloc, &mut outlines)?;
        if outlines.len() != read.len() {
            return Err(NamesError::OutlineCount { krate: input.name, files: read.len(), outlines: outlines.len() });
        }
        for (&(path, text), outlined) in read.iter().zip(outlines) {
            set.add(file_of(path, text, outlined, input.shown_from, bump))
                .map_err(|error| NamesError::TreeRecord { krate: input.name, error })?;
        }
    }
    let tree = walked.ok_or(NamesError::WalkUnbounded { krate: input.name })?;
    if let (Some(dirs), Some(paths)) = (&dirs, inventory) {
        dirs.validate(paths).map_err(|error| NamesError::DirModules { krate: input.name, error })?;
    }

    // Each walked module's own text, lowered.
    par.stage(crate::task::Stage::Lower);
    let listed = if input.implicit.proc_macro {
        sources.proc_exports(index).map_err(|why| NamesError::ProcExports { krate: input.name, why })?
    } else {
        None
    };
    // The root's attributes first: its `#![register_tool]`s are the crate's tools, which every
    // module's lowering reads to know an item's taker (names-attr-3).
    let root = set.at(u32_to_usize(root_file));
    let attrs = file_attrs(cfg, &root.outline, root.text, alloc);
    let recursion_limit = effective_recursion_limit(input.name, &attrs)?;
    let tools = crate_tools(&attrs, alloc);
    let mut low = lower_modules(input.key, input.implicit, graph.sysroot().bstd == Some(id), edition, cfg, &tools, &set, &tree, dirs.as_ref(), listed, notes, par, opts, None, sources.attr_order(), bump)
        .map_err(|error| NamesError::TreeRecord { krate: input.name, error })?;
    let root_attrs = RootAttrs {
        no_std: attrs.no_std,
        no_core: attrs.no_core,
        arbitrary_ints: attrs.arbitrary_ints || input.implicit.std.default_arbitrary_ints() || edition::is_bl_file(input.root),
        recursion_limit,
    };
    let macro_exports = core::mem::replace(&mut low.macro_exports, GuardedVec::new_in(alloc));
    let root_bytes = root_record_of(graph, input, id, root.id, &attrs, &tree, &mut low, &macro_exports, built, notes, bump)?;
    Ok(Prepared { set, tree, low, listed, root_attrs, root_bytes, record: None, cfg_version })
}

/// The crate root's record from the root's lowering (`low.at[0]` is the root) and the crate's
/// `#[macro_export]` macros, aligned.
fn root_record_of<'a>(
    graph: &CrateGraph<'a, &'a str>,
    input: &CrateInput<'a>,
    id: CrateId,
    root_file: ContentId,
    attrs: &Attrs<'a, 'a>,
    tree: &Tree<'a, 'a>,
    low: &mut Lowering<'a>,
    macro_exports: &[(&'a str, ItemKey, MacroShapes)],
    built: &Built<'_, 'a>,
    notes: &mut GuardedVec<'a, NamesNote<'a>>,
    bump: Bump<'a>,
) -> Result<&'a [u8], NamesError<'a>> {
    let alloc = bump.alloc();
    let recursion_limit = effective_recursion_limit(input.name, attrs)?;
    let root_is_bl = edition::is_bl_file(input.root);
    let default_arbitrary_ints = input.implicit.std.default_arbitrary_ints() || root_is_bl;
    let default_features = if root_is_bl && input.implicit.std.default_lang_features().is_empty() {
        edition::BlazeEdition::DEFAULT_LANG_FEATURES
    } else {
        input.implicit.std.default_lang_features()
    };
    let root_attrs = RootAttrs {
        no_std: attrs.no_std,
        no_core: attrs.no_core,
        arbitrary_ints: attrs.arbitrary_ints || default_arbitrary_ints,
        recursion_limit,
    };
    let plan = root_plan(graph, id, input.name, root_attrs, built, notes, bump)?;
    // From 2018 the injected item's name is def-site (rustc's `std_inject`: `ident_span = if
    // edition >= Edition2018 { span } else { call_site }`, `span` with the pass's def-site
    // context): a name the root writes itself is a different name and stands, no duplicate.
    // alloy 2.5.0 under `#![no_std]` (a host unit's features, tempo's precompiles-macros):
    // `pub use alloy_core as core; pub use self::core::primitives;` bound `self::core` to the
    // injected `core` (an item beside an import wins, made.rs), so `alloy::primitives` was not
    // there. The written name is read from the root's own text; one a root macro call writes
    // is not seen (stated gap).
    // A def-site injection must not supply a bare name when the root opts out
    // of implicit preludes. Explicit global paths still use the extern table.
    let root_decls = low.decls.first_mut().ok_or(NamesError::TreeRecord {
        krate: input.name,
        error: TreeRecordError::Malformed { what: "missing root declarations" },
    })?;
    if let Some(name) = plan.injected.filter(|name| {
        input.edition == Edition::E2015 || (!attrs.no_implicit_prelude && !root_binds_type(&root_decls.0, name))
    }) {
        with alloc = alloc {
            root_decls.0.extern_crates.push(ExternCrateDecl {
                target: ExternTarget::Dep(name),
                rename: Rename::Same,
                vis: WrittenVis::Private,
                macro_use: blaze_surface::MacroUse::None,
                pos: 0,
            });
        }
    }
    let root_input = RootInput {
        krate: input.key,
        root_file,
        edition: input.edition,
        attrs,
        tree,
        prelude_import: low.prelude.as_ref(),
        extern_crates: &root_decls.0.extern_crates,
        macro_use: &low.macro_use,
        macro_exports,
        default_arbitrary_ints,
        default_features,
    };
    let mut root_notes = GuardedVec::new_in(alloc);
    let cr = guard(crate_root(&root_input, &plan, &mut root_notes, alloc), alloc);
    notes.extend(root_notes.into_iter().map(NamesNote::Root));
    let bytes = cr.0.write(alloc).map_err(|e| NamesError::RootRecord { krate: input.name, error: RecordError::Refused(e) })?;
    Ok(aligned(&bytes, bump))
}

/// A one-group solve's files and tree from the module tree record `bytes`: the tree is the
/// record's rows; the members' files alone are read and outlined, and the members alone
/// lowered, each checked against what the walk read of it; the crate root is the record's, or
/// made again when the root is a member (its own text's parts, the crate's exports the
/// record's).
fn from_tree_record<'a, S: SourceTexts<'a>, P: Par>(
    graph: &CrateGraph<'a, &'a str>,
    input: &CrateInput<'a>,
    id: CrateId,
    index: usize,
    edition: Edition,
    cfg: &Cfg<'a, 'a>,
    built: &Built<'_, 'a>,
    sources: &S,
    par: &P,
    members: crate::cells::Members<'_>,
    bytes: &'a [u8],
    opts: &ResolveOpts<'a>,
    notes: &mut GuardedVec<'a, NamesNote<'a>>,
    bump: Bump<'a>,
) -> Result<Option<Prepared<'a>>, NamesError<'a>> {
    let alloc = bump.alloc();
    let refuse = |r: crate::cells::MemberRefusal| NamesError::Cells { krate: input.name, error: crate::cells::Unwritten::Member(r) };
    par.stage(crate::task::Stage::Files);
    par.tree_record_read(bytes.len());
    let record = TreeRecord::read(bytes, alloc).map_err(|error| refuse(crate::cells::MemberRefusal::TreeRecord { error }))?;
    par.names_part(crate::task::NamesPart::Outline);
    let n = record.modules.len();
    let stored = aligned_ref(record.crate_root, bump);
    let stored_view = CrateRootView::read(stored).map_err(|error| refuse(crate::cells::MemberRefusal::TreeCrateRoot(error)))?;
    let head = stored_view.head();
    if head.krate != input.key || head.edition != edition || head.root_module != crate::task::root_key(input.key)
        || !record.modules.first().map_or(false, |m| m.key == head.root_module && m.file == input.root && m.path == input.name)
        || record.no_std != head.no_std || record.no_core != head.no_core || record.arbitrary_ints != head.arbitrary_ints
        || record.recursion_limit != head.recursion_limit || !stored_view.tools().eq(record.tools.iter().copied())
    {
        return Ok(None);
    }
    let mut tree = Tree { modules: GuardedVec::with_capacity_in(n, alloc), by_key: HashMap::with_capacity_in(n, alloc), notes: GuardedVec::new_in(alloc), missing: GuardedVec::new_in(alloc) };
    for (i, m) in record.modules.iter().enumerate() {
        if tree.by_key.insert(m.key, i).is_some() {
            return Ok(None);
        }
    }
    // A member in no row: a module the record's walk did not make (one just added).
    if members.members.iter().any(|k| !tree.by_key.contains_key(k)) {
        return Ok(None);
    }
    let mut set = FileSet::new_in(alloc);
    let mut at: GuardedVec<'a, usize> = GuardedVec::new_in(alloc);
    // The modules outside the members that define macros: lowered for the crate's macro table
    // alone (a member's call, and `shadowed`, read every macro of the crate by its text now).
    let mut defining: GuardedVec<'a, usize> = GuardedVec::new_in(alloc);
    for (i, m) in record.modules.iter().enumerate() {
        let member = members.holds(m.key);
        if member {
            at.push(i);
        } else if m.macros > 0 {
            defining.push(i);
        }
        if member || m.macros > 0 {
            if set.find(m.file).is_none() {
                // A file gone: the file set moved under the record. One not read is no gone one.
                let found = sources.source(index, m.file).known().map_err(|error| NamesError::SourceUnread { krate: input.name, error })?;
                let Some(text) = found else { return Ok(None) };
                let defaults = edition::default_extensions_for_path(
                    m.file,
                    edition::default_extensions_for_path(input.root, input.implicit.std.default_extensions()),
                );
                let mut file_outlines = GuardedVec::<Outline<'a>>::with_capacity_in(1, alloc);
                par.outline_files(input.name, &[(m.file, text)], edition, defaults, alloc, &mut file_outlines)?;
                if file_outlines.len() != 1 {
                    return Err(NamesError::OutlineCount { krate: input.name, files: 1, outlines: file_outlines.len() });
                }
                let outlined = file_outlines
                    .pop()
                    .ok_or(NamesError::OutlineCount { krate: input.name, files: 1, outlines: 0 })?;
                set.add(file_of(m.file, text, outlined, input.shown_from, bump))
                    .map_err(|error| NamesError::TreeRecord { krate: input.name, error })?;
            }
        }
    }
    // Remap inline children under the same cfg as a fresh walk. Index siblings
    // together so each parent's outline children are visited only once.
    let root_member = at.first() == Some(&0);
    let cfg_version = stored_view.has_feature("cfg_version");
    if root_member {
        let Some(file) = set.find(input.root) else { return Ok(None) };
        let root = set.at(u32_to_usize(file));
        if file_enables_feature(cfg, &root.outline, root.text, "cfg_version", alloc) != cfg_version {
            return Ok(None);
        }
    }
    let cfg_with_version = cfg_version.then(|| cfg.clone().with_cfg_version(true));
    let cfg = cfg_with_version.as_ref().unwrap_or(cfg);
    let mut inline: HashMap<(u32, &'a str), ItemIndex, Alloc<'a>> = HashMap::new_in(alloc);
    let mut indexed = GuardedVec::new_in(alloc);
    indexed.resize(n, false);
    for m in record.modules.iter() {
        // A module whose text is not read has no file here: nothing of this solve reads one.
        let file = set.find(m.file).unwrap_or(u32::MAX);
        // An inline module of a file read here is found in the file's outline as it is now, by
        // its name under its parent (in the same file, found before it): the record's position
        // moves with every item added before it (the edit to `a` of USE_ADDED moved `r`'s, and
        // `r` was lowered from `b`'s place).
        let item = match (m.item, m.parent) {
            (Some(_), Some(p)) if file != u32::MAX => {
                let Some(parent) = tree.modules.get(u32_to_usize(p)) else { return Ok(None) };
                let Some(seen) = indexed.get_mut(u32_to_usize(p)) else { return Ok(None) };
                if !*seen {
                    let f = set.at(u32_to_usize(file));
                    // Only a full walk can decide which of two enabled declarations
                    // survived a failed #[path = ...] expansion.
                    let duplicate = cfg.find_inline_child(&f.outline, f.text, parent.item, alloc, |name, index| inline.insert((p, name), index));
                    if duplicate.is_some() {
                        return Ok(None);
                    }
                    *seen = true;
                }
                let Some(name) = m.name else { return Ok(None) };
                let Some(&found) = inline.get(&(p, name)) else { return Ok(None) };
                Some(found)
            }
            (item, _) => item.map(ItemIndex),
        };
        tree.modules.push(crate::task::Module {
            key: m.key,
            parent: m.parent.map(u32_to_usize),
            name: m.name,
            file,
            item,
            dir: GuardedString::from_str_in(m.dir, alloc),
            path_dir: GuardedString::from_str_in(m.path_dir, alloc),
            no_implicit_prelude: m.no_implicit_prelude,
            macro_use: m.macro_use,
            path: GuardedString::from_str_in(m.path, alloc),
        });
    }

    // Each member's text as the walk reads it: equal to its row, the walk makes the same
    // children of it.
    par.names_part(crate::task::NamesPart::Walk);
    let mut rows = GuardedVec::new_in(alloc);
    for &i in at.iter() {
        let Some((m, row)) = tree.modules.get(i).zip(record.modules.get(i)) else { return Ok(None) };
        let f = set.at(u32_to_usize(m.file));
        rows.clear();
        let file_attrs = walk_rows(cfg, &f.outline, f.text, m.item, edition, &mut rows, bump);
        if rows[..] != row.rows[..] || file_attrs != row.file_attrs {
            return Ok(None);
        }
    }

    par.stage(crate::task::Stage::Lower);
    let listed = if input.implicit.proc_macro {
        sources.proc_exports(index).map_err(|why| NamesError::ProcExports { krate: input.name, why })?
    } else {
        None
    };
    let (tools, attrs) = if root_member {
        let Some(module) = tree.modules.first() else { return Ok(None) };
        let root = set.at(u32_to_usize(module.file));
        let attrs = file_attrs(cfg, &root.outline, root.text, alloc);
        let recursion_limit = effective_recursion_limit(input.name, &attrs)?;
        let tools = crate_tools(&attrs, alloc);
        let arbitrary_ints = attrs.arbitrary_ints || input.implicit.std.default_arbitrary_ints() || edition::is_bl_file(input.root);
        // The tree also stores these facts outside the embedded crate root.
        // Replacing only the root would leave a later non-root solve stale.
        if recursion_limit != record.recursion_limit || tools[..] != record.tools[..]
            || attrs.no_std != record.no_std || attrs.no_core != record.no_core || arbitrary_ints != record.arbitrary_ints
        {
            return Ok(None);
        }
        (tools, Some((root.id, attrs, recursion_limit)))
    } else {
        (GuardedVec::from_slice_in(&record.tools, alloc), None)
    };
    // The members' notes are kept only when the record holds: a tree made again notes its own.
    let mut own_notes = GuardedVec::<NamesNote<'a>>::new_in(alloc);
    let mut low = lower_modules(input.key, input.implicit, graph.sysroot().bstd == Some(id), edition, cfg, &tools, &set, &tree, None, listed, &mut own_notes, par, opts, Some(at), sources.attr_order(), bump)
        .map_err(|error| NamesError::TreeRecord { krate: input.name, error })?;
    // CrateRootView::read verified strict (name, key) order.
    let exports = GuardedVec::from_iter_in(stored_view.macro_exports(), alloc);
    if members_moved(input.key, &tree, &low, &record, &exports, bump) {
        return Ok(None);
    }
    if !defining.is_empty() {
        // Their macro table rows alone: their scopes, notes and calls are their records'.
        let mut dropped = GuardedVec::<NamesNote<'a>>::new_in(alloc);
        let outside = lower_modules(input.key, input.implicit, graph.sysroot().bstd == Some(id), edition, cfg, &tools, &set, &tree, None, listed, &mut dropped, par, opts, Some(defining), sources.attr_order(), bump)
            .map_err(|error| NamesError::TreeRecord { krate: input.name, error })?;
        let found = with alloc = alloc {
            macros_by_module(&outside.tables.macros)
        };
        if outside.at.iter().any(|&i| tree.modules.get(i).zip(record.modules.get(i)).map_or(true, |(m, row)| {
            found.0.get(&m.key).copied().unwrap_or(0) != u32_to_usize(row.macros)
        })) {
            // A module's macros moved under the record: its inputs moved.
            return Ok(None);
        }
        low.tables.macros.extend(outside.tables.macros);
    }
    let notes = {
        notes.extend(own_notes);
        notes
    };
    let (root_attrs, root_bytes) = match attrs {
        None => (
            RootAttrs {
                no_std: record.no_std,
                no_core: record.no_core,
                arbitrary_ints: record.arbitrary_ints || input.implicit.std.default_arbitrary_ints(),
                recursion_limit: record.recursion_limit,
            },
            stored,
        ),
        Some((root_file, attrs, recursion_limit)) => {
            let root_attrs = RootAttrs {
                no_std: attrs.no_std,
                no_core: attrs.no_core,
                arbitrary_ints: record.arbitrary_ints,
                recursion_limit,
            };
            (root_attrs, root_record_of(graph, input, id, root_file, &attrs, &tree, &mut low, &exports, built, notes, bump)?)
        }
    };
    Ok(Some(Prepared { set, tree, low, listed, root_attrs, root_bytes, record: Some((bytes, record)), cfg_version }))
}

/// The crate's effective macro expansion recursion limit from its root file's attributes, or a
/// typed error when `#![recursion_limit]` is malformed.
fn effective_recursion_limit<'a>(krate: &'a str, attrs: &Attrs<'a, 'a>) -> Result<u32, NamesError<'a>> {
    match attrs.recursion_limit {
        None => Ok(u32::from(crate::RECURSION_LIMIT)),
        Some(Ok(limit)) => Ok(limit),
        Some(Err(attr)) => Err(NamesError::InvalidRecursionLimit { krate, attr }),
    }
}

/// Whether a member's `mod` lines or `#[macro_export]` macros (its record written and read
/// back, the form the tree record's lines were taken in) are not the tree record's row and
/// crate root's: the record's inputs moved.
fn members_moved<'a>(krate: CrateItemKey, tree: &Tree<'a, 'a>, low: &Lowering<'a>, record: &TreeRecord<'a>, exports: &[(&str, ItemKey, MacroShapes)], bump: Bump<'a>) -> bool {
    let alloc = bump.alloc();
    // The record's enum index is sorted by key, not module. Its per-module
    // counts catch deletions while individual lookups check owners and contents.
    let mut counts = GuardedVec::new_in(alloc);
    counts.resize(record.modules.len(), 0usize);
    for e in record.enums.iter() {
        let Some(count) = counts.get_mut(u32_to_usize(e.module)) else { return true };
        *count += 1;
    }
    for (&i, d) in low.at.iter().zip(low.decls.iter()) {
        let Some((key, info)) = module_info(krate, tree, i) else { return true };
        let Some(row) = record.modules.get(i) else { return true };
        let Ok(bytes) = d.0.write(key, &info, alloc) else { return true };
        let Ok(view) = ModuleDeclsView::read(aligned(&bytes, bump)) else { return true };
        let d = with alloc = alloc { guard(DeclsBuilder::from(&view), alloc) };
        let d = &d.0;
        if d.mods.len() != row.lines.len() || d.mods.iter().zip(row.lines.iter()).any(|(c, l)| (c.module, c.macro_use) != *l) {
            return true;
        }
        let mut exported = 0usize;
        for r in d.macro_rules.iter().filter(|r| r.export) {
            exported += 1;
            if exports.binary_search(&(r.name, r.def, r.shapes)).is_err() {
                return true;
            }
        }
        if exported != u32_to_usize(row.exports) {
            return true;
        }
        // Its enums and their variants: what the record answers a solve that does not lower it.
        let mut own: GuardedVec<'a, (ItemKey, &[Variant<&'a str>])> = GuardedVec::from_iter_in(module_enums(d, &low.tables.enums), alloc);
        own.sort_unstable_by_key(|e| e.0);
        own.dedup_by_key(|e| e.0);
        if counts.get(i) != Some(&own.len()) {
            return true;
        }
        for &(key, variants) in own.iter() {
            if !record.enum_of(key).map_or(false, |e| u32_to_usize(e.module) == i && e.variants[..] == *variants) {
                return true;
            }
        }
    }
    let defined = with alloc = alloc {
        macros_by_module(&low.tables.macros)
    };
    low.at.iter().any(|&i| tree.modules.get(i).zip(record.modules.get(i)).map_or(true, |(m, row)| {
        defined.0.get(&m.key).copied().unwrap_or(0) != u32_to_usize(row.macros)
    }))
}

/// How many macros each module's own text defines, by the lowered macro table.
fn macros_by_module<'a, 'b>(macros: &HashMap<ItemKey, MacroSrc<'a>, Alloc<'a>>) -> Guarded<'b, Map<ItemKey, usize>> using alloc: Alloc<'b> {
    let mut defined = guard(Map::new(), alloc);
    for m in macros.values() {
        *defined.0.entry(m.module).or_insert(0) += 1;
    }
    defined
}

/// The module tree record of a walked crate, written: each module's place and file, its `mod`
/// lines and exports from its record read back, what the walk read of its text.
fn tree_record_of<'a>(
    set: &FileSet<'a>,
    tree: &Tree<'a, 'a>,
    decls: &HashMap<ItemKey, (ModuleInfo<&'a str>, Guarded<'a, DeclsBuilder<'a, &'a str>>), Alloc<'a>>,
    macros: &HashMap<ItemKey, MacroSrc<'a>, Alloc<'a>>,
    enums: &HashMap<ItemKey, GuardedVec<'a, Variant<&'a str>>, Alloc<'a>>,
    cfg: &Cfg<'a, 'a>,
    edition: Edition,
    tools: &[&'a str],
    root_attrs: RootAttrs,
    crate_root: &'a [u8],
    bump: Bump<'a>,
) -> Result<GuardedVec<'a, u8>, crate::tree_record::TreeRecordError> {
    let alloc = bump.alloc();
    let defined = with alloc = alloc {
        macros_by_module(macros)
    };
    let mut modules = GuardedVec::with_capacity_in(tree.modules.len(), alloc);
    for m in tree.modules.iter() {
        let f = set.at(u32_to_usize(m.file));
        let mut rows = GuardedVec::new_in(alloc);
        let file_attrs = walk_rows(cfg, &f.outline, f.text, m.item, edition, &mut rows, bump);
        let (lines, exports) = match decls.get(&m.key) {
            Some((_, d)) => (GuardedVec::from_iter_in(d.0.mods.iter().map(|c| (c.module, c.macro_use)), alloc), d.0.macro_rules.iter().filter(|r| r.export).count()),
            None => (GuardedVec::new_in(alloc), 0),
        };
        modules.push(TreeModule {
            key: m.key,
            parent: m.parent.map(u32::try_from).transpose().map_err(|_| TreeRecordError::TooLong { what: "module parent" })?,
            name: m.name,
            file: f.path,
            item: m.item.map(|it| it.0),
            dir: m.dir.as_str(),
            path_dir: m.path_dir.as_str(),
            no_implicit_prelude: m.no_implicit_prelude,
            macro_use: m.macro_use,
            path: m.path.as_str(),
            lines,
            rows,
            file_attrs,
            exports: u32::try_from(exports).map_err(|_| TreeRecordError::TooLong { what: "macro exports" })?,
            macros: u32::try_from(defined.0.get(&m.key).copied().unwrap_or(0))
                .map_err(|_| TreeRecordError::TooLong { what: "macro definitions" })?,
        });
    }
    let mut tree_enums: GuardedVec<'a, TreeEnum<'a>> = GuardedVec::new_in(alloc);
    for (i, m) in tree.modules.iter().enumerate() {
        if let Some((_, d)) = decls.get(&m.key) {
            for (key, variants) in module_enums(&d.0, enums) {
                let module = u32::try_from(i).map_err(|_| TreeRecordError::TooLong { what: "enum module" })?;
                tree_enums.push(TreeEnum { key, module, variants: GuardedVec::from_slice_in(variants, alloc) });
            }
        }
    }
    tree_enums.sort_unstable_by_key(|e| e.key);
    tree_enums.dedup_by_key(|e| e.key);
    let record = TreeRecord {
        modules,
        enums: tree_enums,
        tools: GuardedVec::from_slice_in(tools, alloc),
        no_std: root_attrs.no_std,
        no_core: root_attrs.no_core,
        arbitrary_ints: root_attrs.arbitrary_ints,
        recursion_limit: root_attrs.recursion_limit,
        crate_root,
    };
    record.write(alloc)
}

/// The enums module `d`'s own text declares (its `ModuleDecls` read back), in declaration
/// order, with their variants as the lowering made them (`enums`, the lowered table). The
/// callers sort them by key and keep each once, the tree record's form.
fn module_enums<'d, 'a>(d: &'d DeclsBuilder<'a, &'a str>, enums: &'d HashMap<ItemKey, GuardedVec<'a, Variant<&'a str>>, Alloc<'a>>) -> impl Iterator<Item = (ItemKey, &'d [Variant<&'a str>])> + 'd {
    d.items.iter().filter(|it| it.def.kind == DefKind::Enum).filter_map(move |it| enums.get(&it.def.key).map(|v| (it.def.key, v.as_slice())))
}

#[expect(clippy::too_many_arguments, reason = "module lowering inputs, each named")]
fn lower_modules<'a, P: Par>(
    krate: CrateItemKey,
    implicit: Implicit,
    is_bstd: bool,
    edition: Edition,
    cfg: &Cfg<'a, 'a>,
    tools: &[&'a str],
    set: &FileSet<'a>,
    tree: &Tree<'a, 'a>,
    dirs: Option<&crate::dir_modules::DirWalk<'a, 'a>>,
    listed: Option<&'a [ProcExport<'a>]>,
    notes: &mut impl Extend<NamesNote<'a>>,
    par: &P,
    opts: &ResolveOpts<'a>,
    only: Option<GuardedVec<'a, usize>>,
    order: AttrOrder,
    bump: Bump<'a>,
) -> Result<Lowering<'a>, TreeRecordError> {
    let alloc = bump.alloc();
    let Implicit { entry, proc_macro: harness, .. } = implicit;
    // The modules lowered, ascending: every one, or a one-group solve's members.
    let indices: GuardedVec<'a, usize> = only.unwrap_or_else(|| GuardedVec::from_iter_in(0..tree.modules.len(), alloc));
    let mut run_in = |s_alloc: Alloc<'_>| -> Result<Lowering<'a>, TreeRecordError> {
        let at = indices.as_slice();
        let parallel = opts.parallel_bump.filter(|_| opts.par_workers > 1 && at.len() >= 8);
        let (work_bump, work_out) = match parallel {
            Some(shared) => (shared, shared.alloc()),
            None => (bump, s_alloc),
        };
        let mut parts = GuardedVec::with_capacity_in(at.len(), s_alloc);
        let lower_one = |j: usize| {
            let &i = at.get(j)?;
            let m = tree.modules.get(i)?;
            let file = set.at(u32_to_usize(m.file));
            let fragment = Fragment {
                synthetic_blocks: &[],
                // A file: no expansion wrote it.
                marks: None,
                tokens: FragmentTokens::None,
                module: m.key,
                owner: m.key,
                text: file.text,
                outline: &file.outline,
                items: m.item,
                at: Where::File(m.file),
                depth: 0,
                made: false,
                members_of: None,
                written: file.path,
                kept: None,
            };
            // The root's fragment (the walk's first module) declares the module's list.
            let procs = match listed {
                None => ProcDecls::Text,
                Some(list) => ProcDecls::Module { here: if i == 0 { list } else { &[] } },
            };
            let mut lowered = None;
            let _ = par.call_scratch(&mut |scratch| {
                lowered = Some(crate::task::lower_in_out(
                    LowerCx { krate, tools, edition, cfg, walked: tree, procs, entry: entry && i == 0, harness: harness && i == 0, order },
                    fragment,
                    work_out,
                    scratch.alloc(),
                    work_bump,
                ));
            });
            Some(lowered.unwrap_or_else(|| crate::task::lower_in_out(LowerCx { krate, tools, edition, cfg, walked: tree, procs, entry: entry && i == 0, harness: harness && i == 0, order }, fragment, work_out, work_out, work_bump)))
        };
        if parallel.is_some() {
            par.map(at.len(), lower_one, &mut parts);
        } else {
            for j in 0..at.len() {
                parts.push(lower_one(j));
            }
        }
        if parts.len() != at.len() {
            return Err(TreeRecordError::Malformed { what: "lowered module count" });
        }
        let mut tables = Tables::with_by_place_in(alloc, par.track_by_place());
        let (mut n_macros, mut n_calls, mut n_enums, mut n_impls, mut n_langs, mut n_use_locs, mut n_texts, mut n_members, mut n_ctors, mut n_values, mut n_bodies) = (0usize, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0);
        for p in parts.iter() {
            let p = p.as_ref().ok_or(TreeRecordError::Malformed { what: "lowering batch index" })?;
            n_macros += p.macros.len();
            n_calls += p.calls.len();
            n_enums += p.enums.len();
            n_impls += p.impls.len();
            n_langs += p.langs.len();
            if !p.use_locs.is_empty() {
                n_use_locs += 1;
            }
            n_texts += p.texts.len();
            n_members += p.members.len();
            n_ctors += p.ctors.len();
            n_values += p.values.len();
            n_bodies += p.bodies.len();
        }
        tables.macros.reserve(n_macros);
        tables.calls.reserve(n_calls);
        tables.enums.reserve(n_enums);
        tables.impls.reserve(n_impls);
        tables.langs.reserve(n_langs);
        tables.use_locs.reserve(n_use_locs);
        tables.texts.reserve(n_texts);
        if tables.track_by_place {
            tables.by_place.reserve(n_texts);
        }
        tables.members.reserve(n_members);
        tables.ctors.reserve(n_ctors);
        tables.values.reserve(n_values);
        let mut out = Lowering {
            decls: GuardedVec::with_capacity_in(parts.len(), alloc),
            at: GuardedVec::new_in(alloc),
            tables,
            prelude: None,
            macro_use: GuardedVec::new_in(alloc),
            macro_exports: GuardedVec::new_in(alloc),
            bodies: GuardedVec::with_capacity_in(n_bodies, alloc),
        };
        for (&i, part) in at.iter().zip(parts) {
            let mut part = part.ok_or(TreeRecordError::Malformed { what: "lowering batch index" })?;
            let m = tree.modules.get(i).ok_or(TreeRecordError::Malformed { what: "lowered module index" })?;
            // Discovery is shared across the walk. Keep worker scratch local.
            if let Some(children) = dirs.and_then(|d| d.children.get(&i)) {
                part.lower_with_dir_modules(children.iter().copied(), |child| child)
                    .map_err(|_| TreeRecordError::TooLong { what: "implicit child positions" })?;
            }
            if is_bstd
                && m.name.is_some_and(crate::graph::is_blaze_prelude)
                && m.parent.and_then(|p| tree.modules.get(p)).is_some_and(|p| p.parent == Some(0) && p.name == Some("prelude"))
            {
                let offset = m.item.map_or(0, |item| set.at(u32_to_usize(m.file)).outline.item(item).range.start);
                bind_blaze_prelude(krate, tree, &mut part, Loc { file: m.file, offset })?;
            }
            out.bodies.extend(part.bodies.iter().copied());
            for rules in part.decls.0.macro_rules.iter() {
                if rules.export {
                    out.macro_exports.push((rules.name, rules.def, rules.shapes));
                }
            }
            let prelude = part.prelude.take();
            if i == 0 {
                out.prelude = prelude;
                out.macro_use = core::mem::replace(&mut part.macro_use, GuardedVec::new_in(alloc));
            } else if prelude.is_some() {
                notes.extend(core::iter::once(NamesNote::PreludeImportOutsideRoot { module: m.key }));
            }
            let decls = core::mem::replace(&mut part.decls, guard(DeclsBuilder::new(), alloc));
            let lowered = out.tables.add(m.key, At::File(m.file), part);
            notes.extend(lowered.into_iter().map(NamesNote::Lower));
            out.decls.push(decls);
        }
        Ok(out)
    };
    let mut out = None;
    let _ = par.solve_scratch(&mut |s_alloc| {
        out = Some(run_in(s_alloc));
    });
    let mut out = out.unwrap_or_else(|| run_in(alloc))?;
    out.at = indices;
    Ok(out)
}

/// The edition's public bindings, relative to bstd. Make these ordinary re-exports
/// before solving so the live scope, saved records and group replays all agree.
/// Fill gaps only. The edition module deliberately exports `boxed::Box`
/// alongside `Frame`, even when `cap::Box` is also available.
fn bind_blaze_prelude<'a>(
    krate: CrateItemKey,
    tree: &Tree<'a, 'a>,
    part: &mut Lowered<'a, 'a, '_>,
    module_loc: Loc,
) -> Result<(), TreeRecordError> {
    use blaze_surface::{PathKind, UseDecl, UseForm};

    const BINDINGS: [(&str, &str); 15] = [
        ("cap", "Vec"), ("cap", "String"), ("cap", "Box"), ("cap", "Map"),
        ("cap", "Set"), ("cap", "Soa"), ("cap", "OrderMap"), ("cap", "OrderSet"),
        ("cap", "Alloc"), ("cx", "Cx"), ("fmt", "println"), ("fmt", "print"),
        ("fmt", "format"), ("safety", "RelPath"), ("safety", "Url"),
    ];
    let alloc = part.decls.1;
    let decls = &mut part.decls.0;
    let mut pos = decls.uses.iter().map(|d| d.pos)
        .chain(decls.mods.iter().map(|d| d.pos))
        .chain(decls.extern_crates.iter().map(|d| d.pos))
        .chain(decls.macro_rules.iter().map(|d| d.pos))
        .chain(decls.calls.iter().map(|d| d.pos))
        .max().unwrap_or(0);
    // A glob can import macros alongside values of the same name. Keep only
    // core's language prelude and forwarding between edition modules.
    // Compact use locations in lockstep with the declarations.
    if decls.uses.len() != part.use_locs.len() {
        return Err(TreeRecordError::Malformed { what: "Blaze prelude use locations" });
    }
    let mut kept = 0;
    for read in 0..decls.uses.len() {
        let u = decls.uses.get(read).ok_or(TreeRecordError::Malformed { what: "Blaze prelude use" })?;
        if matches!(u.vis, WrittenVis::Pub) {
            let segments = u.path.segments.as_slice();
            if matches!(u.leaf, UseForm::Glob) {
                let core = matches!((u.path.kind, segments), (PathKind::Plain | PathKind::Abs, ["core", "prelude", _]));
                let sibling = matches!((u.path.kind, segments),
                    (PathKind::Super(1), [name]) | (PathKind::Crate, ["prelude", name])
                        if crate::graph::is_blaze_prelude(name));
                if !core && !sibling {
                    continue;
                }
            } else if use_binds(u, "vec")
                || matches!(segments.first().copied(), Some("std" | "alloc" | "vec"))
                || matches!((u.path.kind, segments), (PathKind::Crate, ["print" | "println" | "format"]))
            {
                continue;
            }
        }
        if read != kept {
            decls.uses.as_mut_slice().swap(kept, read);
            part.use_locs.swap(kept, read);
        }
        kept += 1;
    }
    part.use_locs.truncate(kept);
    decls.uses.truncate(kept);
    decls.items.retain_mut(|item| {
        !(matches!(item.vis, WrittenVis::Pub) && item.ns == Namespace::Macros
            && matches!(item.name, "vec" | "print" | "println" | "format"))
    });
    for (source, name) in BINDINGS {
        let exported = decls.uses.iter().any(|u| matches!(u.vis, WrittenVis::Pub) && use_binds(u, name))
            || decls.items.iter().any(|item| matches!(item.vis, WrittenVis::Pub) && item.name == name);
        if !exported && tree.modules.iter().any(|m| m.parent == Some(0) && m.name == Some(source)) {
            pos = pos.checked_add(1).ok_or(TreeRecordError::TooLong { what: "Blaze prelude import position" })?;
            let path = crate::task::to_path(false, &["crate", source, name], krate, alloc);
            let leaf = UseForm::Named { rename: Rename::Same, types_only: false };
            with alloc = alloc {
                decls.uses.push(UseDecl { path, leaf, vis: WrittenVis::Pub, pos });
            }
            part.use_locs.push(module_loc);
        }
    }
    Ok(())
}

fn use_binds(u: &blaze_surface::UseDecl<&str, blaze_surface::Path<'_, &str>>, name: &str) -> bool {
    match u.leaf {
        blaze_surface::UseForm::Named { rename: Rename::Same, .. } => u.path.segments.last().copied() == Some(name),
        blaze_surface::UseForm::Named { rename: Rename::To(to), .. } => to == name,
        blaze_surface::UseForm::Named { rename: Rename::Underscore, .. } | blaze_surface::UseForm::Glob => false,
    }
}

/// Whether the root's own text binds `name` in the type namespace: an item, a `mod`, a named
/// `use` (as its last segment or its rename) or an `extern crate` (the injected one is added
/// after this is asked).
fn root_binds_type(root: &DeclsBuilder<'_, &str>, name: &str) -> bool {
    root.items.iter().any(|item| item.ns == Namespace::Types && item.name == name)
        || root.mods.iter().any(|m| m.name == name)
        || root.uses.iter().any(|u| use_binds(u, name))
        || root.extern_crates.iter().any(|ec| match (&ec.rename, &ec.target) {
            (Rename::To(to), _) => *to == name,
            (Rename::Same, ExternTarget::Dep(dep)) => *dep == name,
            (Rename::Same, ExternTarget::SelfCrate) | (Rename::Underscore, _) => false,
        })
}

/// The crate root's plan from the graph and the finished crates.
fn root_plan<'a>(
    graph: &CrateGraph<'a, &'a str>,
    id: CrateId,
    krate: &'a str,
    attrs: RootAttrs,
    built: &Built<'_, 'a>,
    notes: &mut GuardedVec<'a, NamesNote<'a>>,
    bump: Bump<'a>,
) -> Result<RootPlan<'a, 'a>, NamesError<'a>> {
    let alloc = bump.alloc();
    let unit = graph.get(id).ok_or(NamesError::NotResolved { krate })?;
    let externs = graph.try_externs(id, attrs).ok_or(NamesError::NotResolved { krate })?;
    notes.extend(externs.dropped.iter().map(|d| NamesNote::ExternDropped { krate, name: d.name, why: d.why }));
    let root_of = |c: CrateId| built.at(c.index()).map(|f| (f.key(), f.root()));
    // A crate the plan names is finished before this one; one that is not is refused by name,
    // never left out of the root (its paths would then resolve to nothing, with no word why).
    let finished = |d: &GraphDep<&'a str>| {
        let dep = graph.get(d.krate).ok_or(NamesError::NoSuchDep { krate, name: d.name, index: d.krate.index() })?;
        root_of(d.krate).ok_or(NamesError::DepNotFinished { krate, name: d.name, dep: dep.name })
    };
    let mut extern_prelude = GuardedVec::new_in(alloc);
    for d in externs.prelude.iter() {
        let (_, root) = finished(d)?;
        extern_prelude.push((d.name, root));
    }
    let mut deps = GuardedVec::new_in(alloc);
    for d in externs.deps.iter() {
        let (dep, root) = finished(d)?;
        deps.push(blaze_surface::Dep { name: d.name, krate: dep, root });
    }
    let macro_use = externs.macro_use.and_then(|c| root_of(c).map(|it| it.1));
    // Blaze still injects the root item `extern crate std` without importing
    // its macros. Only Rust's `#![no_std]` switches the item to `core`.
    let cap_prelude = unit.implicit.std.blaze_edition().filter(|edition| edition.forces_cap_prelude());
    let injected = externs.std_prelude.map(|_| if attrs.no_std && cap_prelude.is_none() { "core" } else { "std" });
    let prelude = externs.std_prelude.map(|p| {
        let mut why = GuardedString::new_in(alloc);
        let Some(other) = built.at(p.krate.index()) else {
            push_fmt(&mut why, format_args!("crate {} not finished", p.krate.0));
            return Err(keep(&why, bump));
        };
        let mut at = other.root();
        let mut scratch = blaze_surface::ThroughScratch::new_in(alloc);
        for segment in p.path {
            let tracked = built.lookup_tracked_in(at, Namespace::Types, segment, &mut scratch);
            built.ask(|| tracked.question(at, Namespace::Types, segment));
            match tracked.binding() {
                Ok(Some(b)) if b.state == BindingState::Determined && b.def.kind == DefKind::Module => at = b.def.key,
                found => {
                    push_fmt(&mut why, format_args!("`{}", other.name()));
                    for s in p.path {
                        push_fmt(&mut why, format_args!("::{s}"));
                    }
                    push_fmt(&mut why, format_args!("`: `{segment}` is {found:?}"));
                    return Err(keep(&why, bump));
                }
            }
        }
        Ok(at)
    });
    Ok(RootPlan { extern_prelude, deps, macro_use, prelude, injected })
}

fn push_fmt(out: &mut GuardedString<'_>, args: fmt::Arguments<'_>) {
    if out.write_fmt(args).is_err() {
        out.push_str("<diagnostic formatting failed>");
    }
}

// ---------------------------------------------------------------------------------------------
// The fill's environment: the crate's records, the finished crates, and what expansions add.

struct Base<'r, 'a, S> {
    library_keys: &'r [Option<CrateItemKey>; 4],
    index: usize,
    key: CrateItemKey,
    edition: Edition,
    blaze_edition: Option<edition::BlazeEdition>,
    defaults: blaze_zir::Extensions,
    shown_from: &'a str,
    /// The crate's build-script outputs, laid over the expansion host.
    #[cfg(feature = "build-script")]
    script: Option<OutputsRef<'a>>,
    cfg: &'r Cfg<'a, 'a>,
    tree: &'r Tree<'a, 'a>,
    /// Crate solves publish generated Rust module conflicts to the walk after workers finish.
    /// Body solves have only their own names diagnostics.
    both_files: Option<&'r Lock<GuardedVec<'a, Loc>>>,
    /// The tables of the walked modules' own texts.
    tables: &'r Tables<'a>,
    /// Crate-level definitions read on demand by the serial record-backed body solve.
    #[cfg(feature = "records")]
    record_macros: Option<&'r RecordMacros<'r, 'a>>,
    decls: &'r HashMap<ItemKey, (ModuleInfo<&'a str>, Guarded<'a, DeclsBuilder<'a, &'a str>>), Alloc<'a>>,
    root: &'r CrateRootBuilder<'a, &'a str>,
    /// A one-group solve's module tree record: the place and `mod` lines of every module
    /// whose text it does not lower.
    record: Option<&'r TreeRecord<'a>>,
    built: &'r Built<'r, 'a>,
    sources: &'r S,
    /// A macro crate whose module's list declared its macros: an expansion declares none.
    listed: bool,
    /// True when this crate is a `proc-macro = true` crate whose root-level expansions may
    /// generate `#[proc_macro*]` functions for the `_DECLS` harness.
    proc_macro: bool,
    /// The crate's expansions kept between solves ([`crate::expansions`]): asked and told by
    /// [`expand_decls`] alone.
    kept: &'r crate::expansions::KeptExpansions<'r, 'a>,
    /// What becomes of the blocks of a body lowered here (D189's seam).
    blocks: BlocksAt,
    /// A body's own solve ([`BlocksAt::Body`]): the modules the crate's expansions made, as the
    /// crate solve finished them: a place, `mod` lines and a parent for a made module the body
    /// is written in (its blocks' parent), read where the run's own made modules are.
    /// `None` in a crate solve.
    made_before: Option<&'r HashMap<ItemKey, MadeModule<'a>, Alloc<'a>>>,
    alloc: Alloc<'a>,
    bump: Bump<'a>,
}

/// What becomes of the blocks of a body lowered in a solve (D189's seam,
/// [`crate::surface::BlockScopes`]).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum BlocksAt {
    /// `Modules`: the crate solve makes them modules of the crate ([`make_blocks`]).
    Crate,
    /// `Bodies`, the crate solve: the body is held ([`HeldBody`]) for its own solve.
    Held,
    /// `Bodies`, one body's own solve ([`solve_held_body`]): its blocks, and those of each
    /// body lowered in them, are made here ([`make_blocks`]).
    Body,
}

fn body_writes(text: &str, scratch: Alloc<'_>) -> bool {
    // Keep an oversized body for prepare_block to refuse. A failed scan
    // cannot prove that a body has no nested items.
    if u32::try_from(text.len()).is_err() {
        return true;
    }
    let nested = with alloc = scratch { blaze_zir::nested::scan(text) };
    nested.end == blaze_zir::nested::NestedEnd::Whole && nested.writes()
}

fn render_tokens<'a>(render: &dyn Fn() -> crate::nested_input::ExpansionTokens<'a>) -> crate::nested_input::ExpansionTokens<'a> {
    render()
}

/// The blocks of `bodies` (written by `writer`, an expansion, or by a file: `None`) as the
/// solve's [`BlocksAt`] says: made, or held. A body is held only when its blocks can write an
/// item ([`blaze_zir::nested::Nested::writes`], the scan [`make_blocks`] reads first):
/// any other body's blocks declare nothing a name or an impl table reads, and its own lowering
/// answers its block-local names.
fn blocks_of<'a, S: SourceTexts<'a>, P: Par>(
    base: &Base<'_, 'a, S>,
    run: &Run<'a, '_, '_>,
    bodies: &[crate::task::BodySrc<'a>],
    writer: Option<HeldBodyWriter<'a>>,
    scratch: Alloc<'_>,
    deferred_tokens: Option<&dyn Fn() -> crate::nested_input::ExpansionTokens<'a>>,
    parallel: Option<(&P, Bump<'a>)>,
) {
    run.record_sites(bodies);
    match base.blocks {
        BlocksAt::Crate | BlocksAt::Body => make_blocks(base, run, bodies, BlockSource::of(writer), scratch, deferred_tokens, parallel),
        BlocksAt::Held => {
            let hold = |mut b: crate::task::BodySrc<'a>| {
                // A macro can emit an out-of-line module. Its file bodies share
                // this batch, but have no slice in the macro's output.
                let writer = writer.filter(|w| crate::expansion_origins::offset_in(w.made.text, b.text).is_some());
                if writer.is_some() && b.tokens.is_none() {
                    b.tokens = deferred_tokens.map(render_tokens);
                }
                run.held.push(shard_of_item_key(b.key), (b, writer));
            };
            if let Some((par, bump)) = parallel.filter(|_| bodies.len() >= 8) {
                // Send only texts, never the token streams' allocators. Only flags leave
                // worker scratch, so tokens and held entries are published in body order.
                let texts = GuardedVec::from_iter_in(bodies.iter().map(|b| b.text), scratch);
                let texts = texts.as_slice();
                let mut flags: GuardedVec<'_, bool> = GuardedVec::with_capacity_in(texts.len(), scratch);
                par.map(texts.len(), |i| {
                    // An unknown body cannot be proved free of nested items.
                    texts.get(i).map_or(true, |text| {
                        crate::task::Scratch::run(&|work| par.call_scratch(work), Arena::of(bump), |work| body_writes(text, work.alloc()))
                    })
                }, &mut flags);
                for (&b, keep) in bodies.iter().zip(flags) {
                    if keep {
                        hold(b);
                    }
                }
            } else {
                for &b in bodies {
                    if body_writes(b.text, scratch) {
                        hold(b);
                    }
                }
            }
        }
    }
}

#[cfg(feature = "records")]
struct RecordMacros<'r, 'a> {
    host: &'r RecordHost<'a>,
    body: ItemKey,
    // The text callback returns only Option. Keep its first error ahead of any
    // missing-text error the items reader reports in response.
    error: core::cell::RefCell<Option<BodySolveError<'a>>>,
}

#[cfg(feature = "records")]
impl<'a> RecordMacros<'_, 'a> {
    fn read_text(&self, of: crate::items_record::TextOf<'_>) -> Option<&'a str> {
        match self.host.read_text(of) {
            Ok(text) => text,
            Err(error) => {
                self.error.borrow_mut().get_or_insert(BodySolveError::Origins { body: self.body, error });
                None
            }
        }
    }

    fn read<T>(&self, result: Result<T, crate::items_record::ItemsRecordError>) -> Option<T> {
        match result {
            Ok(value) => Some(value),
            Err(error) => {
                self.error.borrow_mut().get_or_insert(BodySolveError::Items { body: self.body, error });
                None
            }
        }
    }
}

impl<'a, S> Base<'_, 'a, S> {
    fn keep_declarative<'c, 'm>(
        &self, cache: &'c Prepares<'_>, item: ItemKey, mac: MacroSrc<'m>, krate: CrateItemKey,
        runner: Option<CrateItemKey>, edition: Edition, shape: CallShape,
    ) -> Result<Kept<'c>, ExpandNote<'m>> {
        cache.keep_source(item, mac, krate, runner, edition, shape, self.library_keys.contains(&Some(krate)))
    }

    fn own_macro(&self, def: ItemKey) -> Option<MacroSrc<'a>> {
        #[cfg(feature = "records")]
        if let Some(records) = self.record_macros {
            return records.read(records.host.items.macro_src(def, &|of| records.read_text(of))).flatten();
        }
        self.tables.macros.get(&def).copied()
    }

    /// Where an expansion's procedural macros are declared from: never from its text when
    /// the module's list declared the crate's.
    fn expansion_procs(&self) -> ProcDecls<'a> {
        if self.listed { ProcDecls::Module { here: &[] } } else { ProcDecls::Text }
    }

    /// Macro `def`'s source: this crate's lowered tables (a proc macro is declared by its
    /// crate's text, never by an expansion), else its defining crate's record, the read asked so
    /// the crate's key holds it.
    fn macro_src(&self, def: ItemKey) -> Option<MacroSrc<'a>> {
        if let Some(src) = self.own_macro(def) {
            return Some(src);
        }
        let src = self.built.of(def).and_then(|d| d.macro_of(def));
        if let Some(asked) = self.built.asked {
            asked.ask_macro(def, src);
        }
        src
    }
}

/// Incrementally-maintained sorted, deduplicated list of non-builtin macro names declared in
/// `base.tables.macros` + `run.tables.macros`. Initialized lazily on the first parallel wave of
/// [`FillCx::expand_batch`] and updated in O(log M) whenever [`add_lowered`] adds a non-builtin
/// macro, eliminating per-wave O(M log M) re-scans and re-sorts.
struct ShadowedMacros<'a> {
    initialized: bool,
    names: GuardedVec<'a, &'a str>,
}

impl<'a> ShadowedMacros<'a> {
    fn new_in(alloc: Alloc<'a>) -> ShadowedMacros<'a> {
        ShadowedMacros { initialized: false, names: GuardedVec::new_in(alloc) }
    }

    fn insert_sorted(&mut self, name: &'a str) {
        if let Err(pos) = self.names.binary_search(&name) {
            self.names.insert_shift(pos, name);
        }
    }
}

#[inline]
fn shard_of_str(s: &str) -> usize {
    let b = s.as_bytes();
    let n = b.len();
    let a = b.first().copied().unwrap_or(0);
    let m = b.get(n / 2).copied().unwrap_or(0);
    let z = b.last().copied().unwrap_or(0);
    let p = b.get(n.saturating_sub(2)).copied().unwrap_or(0);
    (usize::from(a) ^ (usize::from(m) << 1) ^ (usize::from(z) << 2) ^ (usize::from(p) << 3) ^ n)
        & (SHARDS - 1)
}

/// Sort the original positions with the position itself breaking ties. Applying each
/// permutation cycle in place keeps scratch to one word per element even for large notes.
fn stable_order<T>(values: &mut [T], compare: impl Fn(&T, &T) -> core::cmp::Ordering) using alloc: Alloc<'_> {
    if values.iter().zip(values.iter().skip(1)).all(|(a, b)| !compare(a, b).is_gt()) {
        return;
    }
    let mut positions = guard(Vec::with_capacity(values.len()), alloc);
    positions.0.extend_from_iter(0..values.len());
    let order = positions.0.as_mut_slice();
    // Sorting permutes exactly 0..values.len(). Each replacement writes the
    // current in-range index back, so every cycle stays in both slices.
    order.sort_unstable_by(|&a, &b| compare(&values[a], &values[b]).then(a.cmp(&b)));
    for start in 0..order.len() {
        let mut at = start;
        while order[at] != start {
            let next = core::mem::replace(&mut order[at], at);
            values.swap(at, next);
            at = next;
        }
        order[at] = at;
    }
}

#[inline]
fn note_sort_key(note: &NamesNote<'_>) -> (u8, Option<ItemKey>, u32, u32) {
    match note {
        NamesNote::Lower(l) => (0, None, l.at.file, l.at.offset),
        NamesNote::Root(_) => (1, None, 0, 0),
        NamesNote::PreludeImportOutsideRoot { module } => (2, Some(*module), 0, 0),
        NamesNote::DeclsRecord { module, .. } => (3, Some(*module), 0, 0),
        NamesNote::Expand { call, at, .. } => (
            4,
            Some(*call),
            at.map_or(u32::MAX, |l| l.file),
            at.map_or(u32::MAX, |l| l.offset),
        ),
        NamesNote::Made { at, .. } => (5, None, at.file, at.offset),
        NamesNote::ExternDropped { .. } => (6, None, 0, 0),
    }
}

#[inline]
fn shard_of_note(note: &NamesNote<'_>) -> usize {
    let key = note_sort_key(note);
    let item_mix = key.1.map_or(0, shard_of_item_key);
    (usize::from(key.0) ^ item_mix ^ u32_to_usize(key.2) ^ (u32_to_usize(key.3) >> 3)) & (SHARDS - 1)
}

/// 64-way cache-line-padded sharded append-only staging log merged deterministically in sorted
/// key order by callers (Rules 11, 12, 21, 25, 86).
struct ShardedLog<'a, T> {
    shards: GuardedVec<'a, CachePadded<Lock<GuardedVec<'a, T>>>>,
}

impl<'a, T> ShardedLog<'a, T> {
    fn new_in(lock_name: &'static str, alloc: Alloc<'a>) -> Self {
        let mut shards = GuardedVec::with_capacity_in(SHARDS, alloc);
        for _ in 0..SHARDS {
            shards.push(CachePadded::new(Lock::new(lock_name, GuardedVec::new_in(alloc))));
        }
        Self { shards }
    }

    #[inline]
    fn push(&self, shard: usize, item: T) {
        if let Some(entry) = self.shards.get(shard & (SHARDS - 1)) {
            entry.0.lock().push(item);
        }
    }

    fn into_vec(self) -> GuardedVec<'a, T> using alloc: Alloc<'a> {
        let mut owned: GuardedVec<'a, GuardedVec<'a, T>> = GuardedVec::with_capacity_in(SHARDS, alloc);
        let mut total = 0usize;
        for s in self.shards {
            let v = s.0.into_inner();
            total += v.len();
            owned.push(v);
        }
        let mut out = GuardedVec::with_capacity_in(total, alloc);
        for v in owned {
            out.extend(v);
        }
        out
    }
}

#[derive(Clone, Copy)]
enum FileUse {
    // Items are keyed by the expansion call, so callers may share a file id.
    Include,
    // Items are keyed by (file id, item index). Share the outline only.
    Module,
}

/// Concurrent file table for [`Run`]: all walked/base files are read completely lock-free; only
/// rare macro-discovered `mod x;` files touch the sharded path index and append-only file list.
struct RunFiles<'a> {
    base: &'a [&'a SourceFile<'a>],
    base_index: Option<&'a FileIndex<'a>>,
    initial_files: GuardedVec<'a, &'a SourceFile<'a>>,
    initial_index: FileIndex<'a>,
    added_files: CachePadded<ReadLock<GuardedVec<'a, &'a SourceFile<'a>>>>,
    added_index: ShardedReadMap<'a, &'a str, u32>,
    alloc: Alloc<'a>,
}

impl<'a> RunFiles<'a> {
    fn from_set(set: FileSet<'a>) -> Self {
        let FileSet { base, base_index, files, index, alloc } = set;
        Self {
            base,
            base_index,
            initial_files: files,
            initial_index: index,
            added_files: CachePadded::new(ReadLock::new("names.run.files.added", GuardedVec::new_in(alloc))),
            added_index: ShardedReadMap::new_in("names.run.files.index", alloc),
            alloc,
        }
    }

    #[inline]
    fn initial_len(&self) -> usize {
        self.base.len() + self.initial_files.len()
    }

    /// File `i`: lock-free for all walked/base files; shared read lock only for macro-added files.
    #[inline]
    fn get(&self, i: usize) -> Option<&'a SourceFile<'a>> {
        if let Some(&file) = self.base.get(i) {
            return Some(file);
        }
        let after_base = i.checked_sub(self.base.len())?;
        if let Some(&file) = self.initial_files.get(after_base) {
            return Some(file);
        }
        let own = after_base.checked_sub(self.initial_files.len())?;
        self.added_files.0.read().get(own).copied()
    }

    /// Finds `path`: lock-free for walked/base files, sharded read lock for macro-added files.
    #[inline]
    fn find(&self, path: &str) -> Option<u32> {
        if let Some(&at) = self.initial_index.get(path) {
            return Some(at);
        }
        if let Some(&at) = self.base_index.and_then(|b| b.get(path)) {
            return Some(at);
        }
        self.added_index.get_copied(shard_of_str(path), path)
    }

    /// Load outside the lock, then recheck the index before publishing.
    fn get_or_add(&self, path: &str, usage: FileUse, load: impl FnOnce() -> Option<&'a SourceFile<'a>>) -> Option<(u32, &'a SourceFile<'a>)> {
        let known = self.find(path);
        let mut file = match known {
            Some(at) => {
                let file = self.get(u32_to_usize(at))?;
                if matches!(usage, FileUse::Include) {
                    return Some((at, file));
                }
                file
            }
            None => load()?,
        };
        let initial_len = self.initial_len();
        let shard = shard_of_str(file.path);
        let mut added = self.added_files.0.write();
        let publish = if known.is_some() {
            false
        } else if let Some(at) = self.added_index.get_copied(shard, file.path) {
            file = *added.get(u32_to_usize(at).checked_sub(initial_len)?)?;
            if matches!(usage, FileUse::Include) {
                return Some((at, file));
            }
            false
        } else {
            true
        };
        let Ok(at) = u32::try_from(initial_len.checked_add(added.len())?) else { return None };
        if at == u32::MAX { return None }
        added.push(file);
        if publish {
            self.added_index.insert(shard, file.path, at);
        }
        Some((at, file))
    }

    fn into_files(self) -> GuardedVec<'a, &'a SourceFile<'a>> {
        let added = self.added_files.0.into_inner();
        if self.base.is_empty() && added.is_empty() {
            return self.initial_files;
        }
        let mut all = GuardedVec::with_capacity_in(self.base.len() + self.initial_files.len() + added.len(), self.alloc);
        all.extend_from_slice(self.base);
        all.extend_from_slice(&self.initial_files);
        all.extend_from_slice(&added);
        all
    }
}

/// Concurrent tables for [`Run`]: hot lookup maps (`macros`, `calls`, `enums`) are 64-way
/// cache-line-padded `ReadLock`-sharded while bulk post-solve tables (`texts`, `members`, `impls`,
/// ...) stay in place without rehashing `low.tables`.
struct RunTables<'a> {
    rest: CachePadded<Lock<Tables<'a>>>,
    macros: ShardedReadMap<'a, ItemKey, MacroSrc<'a>>,
    // Keep the search override beside each live call without changing the public CallSrc.
    calls: ShardedReadMap<'a, ItemKey, (CallSrc<'a>, Option<&'a str>)>,
    enums: ShardedReadMap<'a, ItemKey, GuardedVec<'a, Variant<&'a str>>>,
}

impl<'a> RunTables<'a> {
    fn new_in(tables: Tables<'a>, alloc: Alloc<'a>) -> Self {
        debug_assert!(
            tables.macros.is_empty() && tables.calls.is_empty() && tables.enums.is_empty(),
            "source-file macros/calls/enums belong in immutable base.tables before RunTables::new_in"
        );
        Self {
            rest: CachePadded::new(Lock::new("names.run.tables.rest", tables)),
            macros: ShardedReadMap::new_in("names.run.tables.macros", alloc),
            calls: ShardedReadMap::new_in("names.run.tables.calls", alloc),
            enums: ShardedReadMap::new_in("names.run.tables.enums", alloc),
        }
    }

    #[inline]
    fn get_macro(&self, def: ItemKey) -> Option<MacroSrc<'a>> {
        self.macros.get_copied(shard_of_item_key(def), &def)
    }

    #[inline]
    fn macros_len(&self) -> usize {
        self.macros.len()
    }

    fn for_each_macro(&self, f: impl FnMut(&MacroSrc<'a>)) {
        self.macros.for_each_value(f);
    }

    fn any_macro(&self, f: impl FnMut(&MacroSrc<'a>) -> bool) -> bool {
        self.macros.any_value(f)
    }

    #[inline]
    fn get_call(&self, call: ItemKey) -> Option<CallSrc<'a>> {
        self.calls.get_with(shard_of_item_key(call), &call, |entry| entry.0)
    }

    fn included_dir(&self, call: ItemKey) -> Option<&'a str> {
        self.calls.get_with(shard_of_item_key(call), &call, |entry| entry.1).flatten()
    }

    #[inline]
    fn contains_enum(&self, of: ItemKey) -> bool {
        self.enums.contains_key(shard_of_item_key(of), &of)
    }

    #[inline]
    fn with_enum<R>(&self, of: ItemKey, f: impl FnOnce(&[Variant<&'a str>]) -> R) -> Option<R> {
        self.enums.get_with(shard_of_item_key(of), &of, |v| f(v.as_slice()))
    }

    fn values_places(&self, out: &mut GuardedVec<'_, (ItemKey, u32)>) {
        let rest = self.rest.0.lock();
        out.extend(rest.values.iter().map(|v| v.place));
    }

    fn for_each_proc_harness(&self, mut f: impl FnMut((At, u32, crate::task::ProcHarnessEntry<'a>))) {
        let rest = self.rest.0.lock();
        for &entry in rest.proc_harness.iter() {
            f(entry);
        }
    }

    fn add<'s>(&self, owner: ItemKey, at: At, dir: Option<&'a str>, part: Lowered<'a, 'a, 's>) -> GuardedVec<'s, LowerNote<'a>> {
        let Lowered { macros, calls, enums, impls, langs, use_locs, texts, members, ctors, notes, values, proc_harness, .. } = part;
        for (k, v) in macros {
            self.macros.insert(shard_of_item_key(k), k, v);
        }
        // The one door a lowered call enters the tables by: its calling text is `at`
        // (crate::expansion_origins `CallInText::text`).
        for (call, mut src) in calls {
            if let Some(place) = src.place.as_mut() {
                place.text = Some(at);
            }
            self.calls.insert(shard_of_item_key(call), call, (src, dir));
        }
        for (k, v) in enums {
            self.enums.insert(shard_of_item_key(k), k, v);
        }
        if !members.is_empty()
            || !values.is_empty()
            || !proc_harness.is_empty()
            || !ctors.is_empty()
            || !impls.is_empty()
            || !langs.is_empty()
            || !use_locs.is_empty()
            || !texts.is_empty()
        {
            let mut rest = self.rest.0.lock();
            for (owner, list) in members {
                rest.join_members(owner, list);
            }
            rest.values.extend(values);
            for (entry, ord) in proc_harness.into_iter().zip(0u32..) {
                rest.proc_harness.push((at, ord, entry));
            }
            rest.ctors.extend(ctors.into_iter().map(|k| (k, ())));
            rest.impls.extend(impls);
            rest.langs.extend(langs);
            if !use_locs.is_empty() {
                rest.use_locs.insert(owner, use_locs);
            }
            for t in texts.into_iter() {
                if rest.track_by_place {
                    rest.by_place.insert((at, t.item), t.key);
                }
                rest.texts.insert(t.key, (t, at));
            }
        }
        notes
    }

    fn into_tables(self, base_tables: Tables<'a>) -> Tables<'a> {
        let mut out = self.rest.0.into_inner();
        if !base_tables.macros.is_empty() {
            out.macros = base_tables.macros;
        }
        if !base_tables.calls.is_empty() {
            out.calls = base_tables.calls;
        }
        if !base_tables.enums.is_empty() {
            out.enums = base_tables.enums;
        }
        self.macros.drain_into(&mut out.macros);
        out.calls.reserve(self.calls.len());
        self.calls.for_each_entry(|&key, &(src, _)| { out.calls.insert(key, src); });
        self.enums.drain_into(&mut out.enums);
        out
    }
}

/// A body's place in its module, retained independently of block discovery.
#[derive(Clone, Copy)]
pub(crate) struct BodySite {
    pub(crate) module: ItemKey,
    pub(crate) key: ItemKey,
    pub(crate) place: (ItemKey, u32),
}

/// What the expansions of one crate add, shared by the fill's threads.
struct Run<'a, 'r, 'p> {
    files: RunFiles<'a>,
    tables: RunTables<'a>,
    expansions: ShardedReadMap<'a, ItemKey, Expansion<'a>>,
    made: ShardedReadMap<'a, ItemKey, MadeModule<'a>>,
    // Appended as modules are published. Only the sorted new keys of each round reach the solver.
    made_keys: Lock<GuardedVec<'a, ItemKey>>,
    notes: ShardedLog<'a, NamesNote<'a>>,
    /// Each body's outermost block module: where the body is written (`BodySrc::place`), which
    /// its textual scope goes on from. Lookups only.
    block_places: ShardedReadMap<'a, ItemKey, (ItemKey, u32)>,
    body_sites: Lock<GuardedVec<'a, BodySite>>,
    /// The bodies whose blocks are left to their own solve ([`BlocksAt::Held`]), each with the
    /// expansion that wrote it.
    held: ShardedLog<'a, (crate::task::BodySrc<'a>, Option<HeldBodyWriter<'a>>)>,
    /// Each declarative macro this crate's item calls name, prepared once: the call's set,
    /// shared by every crate it resolves (a definition is keyed by its defining item, which
    /// names its crate).
    prepares: &'r Prepares<'p>,
    /// Fast-path atomic flag indicating whether [`Self::shadowed_macros`] has been initialized.
    shadowed_init: CachePadded<AtomicBool>,
    /// Incremental sorted set of shadowed (non-builtin) macro names for `expand_batch`.
    shadowed_macros: CachePadded<ReadLock<ShadowedMacros<'a>>>,
}

impl<'a, 'r, 'p> Run<'a, 'r, 'p> {
    fn new_in(files: FileSet<'a>, prepares: &'r Prepares<'p>, alloc: Alloc<'a>) -> Run<'a, 'r, 'p> {
        Self::with_tables_in(files, prepares, Tables::new_in(alloc), alloc)
    }

    fn with_tables_in(files: FileSet<'a>, prepares: &'r Prepares<'p>, tables: Tables<'a>, alloc: Alloc<'a>) -> Run<'a, 'r, 'p> {
        Run {
            prepares,
            files: RunFiles::from_set(files),
            tables: RunTables::new_in(tables, alloc),
            expansions: ShardedReadMap::new_in("names.run.expansions", alloc),
            made: ShardedReadMap::new_in("names.run.made", alloc),
            made_keys: Lock::new("names.run.made_keys", GuardedVec::new_in(alloc)),
            notes: ShardedLog::new_in("names.run.notes", alloc),
            block_places: ShardedReadMap::new_in("names.run.block_places", alloc),
            body_sites: Lock::new("names.run.body_sites", GuardedVec::new_in(alloc)),
            held: ShardedLog::new_in("names.run.held", alloc),
            shadowed_init: CachePadded::new(AtomicBool::new(false)),
            shadowed_macros: CachePadded::new(ReadLock::new("names.run.shadowed_macros", ShadowedMacros::new_in(alloc))),
        }
    }

    fn record_sites(&self, bodies: &[crate::task::BodySrc<'_>]) {
        if !bodies.is_empty() {
            self.body_sites.lock().extend(bodies.iter().map(|body| BodySite {
                module: body.module,
                key: body.key,
                place: body.place,
            }));
        }
    }

    /// The solver's buffer length counts the fixed chain followed by all made keys it has
    /// seen. A fresh solve (including a fresh scratch frame) starts at zero.
    fn append_made(&self, chain: &[ItemKey], out: &mut GuardedVec<'_, ItemKey>) {
        if out.is_empty() {
            out.extend_from_slice(chain);
        }
        let seen = out.len().saturating_sub(chain.len());
        out.extend(self.made_keys.lock().iter().skip(seen).copied());
    }

    #[inline]
    fn note(&self, note: NamesNote<'a>) {
        self.notes.push(shard_of_note(&note), note);
    }

    fn extend_notes(&self, notes: impl IntoIterator<Item = NamesNote<'a>>) {
        for note in notes {
            self.note(note);
        }
    }
}

struct Facts<'r, 'a, 'rp, 'p, S> {
    base: &'r Base<'r, 'a, S>,
    run: &'r Run<'a, 'rp, 'p>,
}

/// This crate's enums for the cell core: the lowered text's, then the expansions' so far.
impl<'a, S> crate::cells::EnumNames<&'a str> for Facts<'_, 'a, '_, '_, S> {
    fn holds(&self, of: ItemKey) -> bool {
        self.base.tables.enums.contains_key(&of) || self.run.tables.contains_enum(of) || self.recorded_enum(of).is_some()
    }

    fn variant(&self, of: ItemKey, ns: Namespace, name: &'a str) -> crate::cells::DepAnswer {
        let answer = |variants: &[Variant<&str>]| match variant_answer(variants.iter().copied(), ns, name) {
            NameAnswer::Found { def, vis, .. } => crate::cells::DepAnswer::Found(def, vis),
            NameAnswer::Absent => crate::cells::DepAnswer::NotFound,
        };
        if let Some(v) = self.base.tables.enums.get(&of) {
            return answer(v);
        }
        if let Some(ans) = self.run.tables.with_enum(of, answer) {
            return ans;
        }
        match self.recorded_enum(of) {
            Some(v) => answer(v),
            None => crate::cells::DepAnswer::Unknown,
        }
    }
}

impl<'a, S> Facts<'_, 'a, '_, '_, S> {
    /// An enum of a module this one-group solve did not lower, as the module tree record holds
    /// it (the module's text is the record's: `members_moved` walked again otherwise). A lowered
    /// module's enums are the tables' (equal to its row), an expansion's are the run's.
    fn recorded_enum(&self, of: ItemKey) -> Option<&[Variant<&'a str>]> {
        self.base.record.and_then(|r| r.enum_of(of)).map(|e| &e.variants[..])
    }
}

impl<'a, S> ScopeFacts for Facts<'_, 'a, '_, '_, S> {
    type Name = &'a str;

    fn module(&self, module: ItemKey) -> Result<ModuleInfo<&'a str>, SurfaceError> {
        self.module_with_origin(module).map(|(info, _)| info)
    }

    fn module_with_origin(&self, module: ItemKey) -> Result<(ModuleInfo<&'a str>, ModuleOrigin), SurfaceError> {
        if let Some(it) = self.base.decls.get(&module) {
            return Ok((it.0, ModuleOrigin::Named));
        }
        // Only walked declarations are stored in the tree record.
        if let (Some(_), Some(&i)) = (self.base.record, self.base.tree.by_key.get(&module)) {
            return module_info(self.base.key, self.base.tree, i)
                .map(|(_, info)| (info, ModuleOrigin::Named))
                .ok_or(SurfaceError::NoRecord { fact: "ModuleDecls", item: module });
        }
        if let Some(it) = self.base.made_before.and_then(|m| m.get(&module)) {
            return Ok((it.info, it.origin));
        }
        self.run.made
            .get_with(shard_of_item_key(module), &module, |it| (it.info, it.origin))
            .ok_or(SurfaceError::NoRecord { fact: "ModuleDecls", item: module })
    }

    fn detached_call_depth(&self, call: ItemKey) -> u32 {
        self.run.tables.get_call(call).map_or(0, |src| src.depth)
    }

    fn with_decls<R>(&self, module: ItemKey, f: impl FnOnce(&DeclsBuilder<'_, Self::Name>) -> R) -> Result<R, SurfaceError> {
        if let Some(it) = self.base.decls.get(&module) {
            return Ok(f(&it.1.0));
        }
        if let Some(it) = self.base.made_before.and_then(|m| m.get(&module)) {
            return Ok(f(&it.decls.0));
        }
        self.run.made
            .get_with(shard_of_item_key(module), &module, |it| f(&it.decls.0))
            .ok_or(SurfaceError::NoRecord { fact: "ModuleDecls", item: module })
    }

    fn with_crate_root<R>(&self, krate: CrateItemKey, f: impl FnOnce(&CrateRootBuilder<'_, Self::Name>) -> R) -> Result<R, SurfaceError> {
        if krate == self.base.key {
            Ok(f(self.base.root))
        } else {
            Err(SurfaceError::NoCrateRecord { fact: "CrateRoot", krate })
        }
    }

    fn with_expansion<R>(&self, call: ItemKey, f: impl FnOnce(Option<&DeclsBuilder<'_, Self::Name>>) -> R) -> Result<R, SurfaceError> {
        Ok(self.run.expansions.with_opt(shard_of_item_key(call), &call, |opt| match opt {
            Some(e) => match e.decls() {
                Some(d) => f(Some(d)),
                None => {
                    let empty = guard(DeclsBuilder::new(), self.base.alloc);
                    f(Some(&empty.0))
                }
            },
            None => f(None),
        }))
    }

    /// A derive's helpers from its `attributes(..)`, as written: a proc derive's
    /// (`#[proc_macro_derive(D, attributes(h))]`) and a built-in derive's, which the pinned
    /// library writes the same way (core/src/default.rs `#[rustc_builtin_macro(Default,
    /// attributes(default))]`), kept in its record (names-attr-4). A macro that is no derive
    /// declares none.
    fn derive_helpers(&self, derive: ItemKey, out: &mut GuardedVec<'_, &'a str>) -> Result<(), SurfaceError> {
        let src = self.run.tables
            .get_macro(derive)
            .or_else(|| self.base.macro_src(derive));
        let Some(src) = src else {
            return Err(SurfaceError::NoRecord { fact: "MacroSrc", item: derive });
        };
        match src.body {
            MacroBody::Proc { kind: ProcKind::Derive, helpers } | MacroBody::BuiltinDerive { helpers } => {
                out.extend(ProcAttr::helper_names(helpers));
                Ok(())
            }
            MacroBody::Rules(_) | MacroBody::Macro2 { .. } | MacroBody::BuiltinFn(_) | MacroBody::BuiltinOther(_) | MacroBody::Proc { .. } => Ok(()),
        }
    }

    /// A module a one-group solve does not lower: its `mod` lines are the tree record's.
    fn mod_lines(&self, module: ItemKey, out: &mut GuardedVec<'_, (ItemKey, bool)>) -> bool {
        let Some(record) = self.base.record else { return false };
        if self.base.decls.contains_key(&module) {
            return false;
        }
        match self.base.tree.by_key.get(&module) {
            Some(&i) => {
                let Some(row) = record.modules.get(i) else { return false };
                out.extend_from_slice(&row.lines);
                true
            }
            None => false,
        }
    }

    fn call_textual_transparent(&self, call: ItemKey, def: ItemKey) -> bool {
        // `PROC_MACRO_HARNESS` only emits `static _DECLS` (no `macro_rules!`, `#[macro_use] mod`,
        // or nested calls). `KEEP_ITEM` (`CallRole::Keep`) is intentionally NOT marked
        // unconditionally transparent: re-lowering the kept item can emit remaining derives,
        // attributes, or inline modules with `macro_rules!`, which would trip
        // `verify_textual_transparent`'s inductive `nested_call_not_transparent` check.
        if def == crate::cells::PROC_MACRO_HARNESS.key {
            return true;
        }
        let src = self
            .base
            .tables
            .calls
            .get(&call)
            .copied()
            .or_else(|| self.run.tables.get_call(call));
        let Some(src) = src else {
            return false;
        };
        let mac = self
            .base
            .tables
            .macros
            .get(&def)
            .copied()
            .or_else(|| self.run.tables.get_macro(def))
            .or_else(|| self.base.macro_src(def));
        let Some(mac) = mac else {
            return false;
        };
        let cached = self.run.prepares.textual_effect(def, mac.name, mac.local_inner, mac.body);
        if cached.bare_self_call {
            let safe_self = (src.name == mac.name && !mac.local_inner) || (mac.local_inner && mac.export);
            if !safe_self {
                return false;
            }
        }
        match cached.effect {
            blaze_zir::nested::TextualEffect::Never => true,
            blaze_zir::nested::TextualEffect::IfInputMay => {
                src.kind == CallShape::FnLike
                    && !blaze_zir::nested::call_input_may_emit_textual(src.input)
            }
            blaze_zir::nested::TextualEffect::Always => false,
        }
    }
}

struct FillCx<'r, 'a, 'rp, 'p, S> {
    base: &'r Base<'r, 'a, S>,
    run: &'r Run<'a, 'rp, 'p>,
    facts: Facts<'r, 'a, 'rp, 'p, S>,
    /// The caller's stage mark ([`crate::task::Par::stage`]): an expansion is its own stretch.
    mark: &'r dyn Fn(crate::task::Stage),
    /// The caller's part mark ([`crate::task::Par::expand_part`]).
    part: PartMark<'r>,
    /// The caller's call mark ([`crate::task::Par::expand_call`]).
    seen: &'r dyn Fn(ItemKey, &str),
    /// The caller's call scratch ([`crate::task::Par::call_scratch`]).
    scratch: CallScratch<'r>,
}

/// [`crate::task::Par::expand_part`] as [`expand_decls`] takes it.
type PartMark<'r> = &'r dyn Fn(ExpandPart, &str, usize);

/// [`crate::task::Par::call_scratch`] as [`expand_decls`] takes it.
type CallScratch<'r> = &'r dyn Fn(&mut dyn FnMut(Arena<'_>)) -> crate::task::Scratch;

impl<'a, 'p: 'a, S: SourceTexts<'a>> FillCx<'_, 'a, '_, 'p, S> {
    fn expand_call<P: Par>(&self, call: ItemKey, def: Def, parallel: Option<(&P, Bump<'a>)>) {
        (self.mark)(crate::task::Stage::Expand);
        (self.part)(ExpandPart::Find, "", 0);
        // A refused call is stored REFUSED, never as an empty expansion (rules 3 and 19): its
        // module's scope then holds the refusal (`crate::refused::write_refused`), and a name
        // looked up behind it is unknown because of it, not absent.
        let env = crate::refused::EnvRefusal::new_in(self.base.bump);
        // The note that refuses the call: the last the driver notes for it before it returns
        // nothing (every way it does notes why first), kept for the names record's row.
        let last = core::cell::Cell::new(None);
        let expansion = match expand_decls(self.base, self.run, call, def, self.part, self.seen, self.scratch, &env, &last, parallel) {
            Some((decls, made)) => Expansion::from_decls(decls, made, self.base.bump),
            None => {
                let src = self.base.tables.calls.get(&call).copied().or_else(|| self.run.tables.get_call(call));
                // `OUT_DIR` is set for the package (it has a build script) but not known: no
                // outputs record is joined (crate_env.rs `CrateEnv::of`).
                #[cfg(feature = "build-script")]
                let script_missing = self.base.script.is_none();
                #[cfg(not(feature = "build-script"))]
                let script_missing = true;
                let out_dir_unknown = script_missing
                    && self.base.sources.crate_env(self.base.index).map_or(false, |e| e.get("OUT_DIR") == Err(crate::crate_env::EnvUnknown));
                let refused = crate::refused::Refused::of(src.map(|s| (s.module, s.name)), env.first(), out_dir_unknown);
                Expansion::from_refusal(refused, last.get().map(|note| (note, env.first())), self.base.bump)
            }
        };
        (self.part)(ExpandPart::Store, "", 0);
        self.run.expansions.insert(shard_of_item_key(call), call, expansion);
        (self.part)(ExpandPart::End, "", 0);
        (self.mark)(crate::task::Stage::Solve);
    }
}

#[derive(Clone, Copy)]
enum WaveDefinition<'r, 'a> {
    Skipped,
    Declarative(Kept<'r>),
    Failed(&'a ExpandNote<'a>),
    Written,
}

/// Read-only inputs snapshotted on the main thread before a parallel macro expansion wave.
struct ParCallInput<'r, 'a> {
    call: ItemKey,
    def_key: ItemKey,
    definition: WaveDefinition<'r, 'a>,
    src: CallSrc<'a>,
    mac: MacroSrc<'a>,
    from_dep: bool,
    def_krate: CrateItemKey,
    def_edition: Edition,
    runner: Option<CrateItemKey>,
    file: ExpansionFile<'a>,
    module_path: Option<&'r str>,
    in_block: bool,
}

enum PrepCall<'r, 'a> {
    Serial,
    Parallel(ParCallInput<'r, 'a>),
}

enum ParCallResult<'a> {
    Serial,
    Empty {
        kept: crate::expansions::KeptPar<'a>,
        notes: GuardedVec<'a, NamesNote<'a>>,
        eager_checked: GuardedVec<'a, &'a str>,
        called_seen: bool,
    },
    Failed {
        kept: crate::expansions::KeptPar<'a>,
        notes: GuardedVec<'a, NamesNote<'a>>,
        last: Option<ExpandNote<'a>>,
        env_first: Option<&'a str>,
        eager_checked: GuardedVec<'a, &'a str>,
    },
    Ready {
        kept: crate::expansions::KeptPar<'a>,
        src: CallSrc<'a>,
        decls: Guarded<'a, DeclsBuilder<'a, &'a str>>,
        made: &'a ExpansionText<'a>,
        column: Option<blaze_expand::origin_column::OriginsRef<'a>>,
        out: Lowered<'a, 'a, 'a>,
        mods: GuardedVec<'a, ModMade<'a>>,
        bodies: GuardedVec<'a, crate::task::BodySrc<'a>>,
        tokens: Option<crate::nested_input::ExpansionTokens<'a>>,
        synthetic_blocks: GuardedVec<'a, u32>,
        notes: GuardedVec<'a, NamesNote<'a>>,
        eager_checked: GuardedVec<'a, &'a str>,
    },
}

/// Snapshot call-site data without borrowing the file's allocator.
#[derive(Clone, Copy)]
struct ExpansionFile<'a> {
    path: &'a str,
    shown: &'a str,
    text: &'a str,
    at: u32,
    verification: blaze_zir::VerificationEnabled,
}

impl<'a> ExpansionFile<'a> {
    fn new(file: &SourceFile<'a>, at: u32) -> Self {
        Self { path: file.path, shown: file.shown, text: file.text, at, verification: file.outline.verification() }
    }

    fn place<'h>(
        self,
        what: PlaceOf,
        module: Option<&'h str>,
        env: Option<&crate::crate_env::CrateEnv<'_>>,
        cache: &'h core::cell::OnceCell<Option<GuardedString<'a>>>,
        bump: Bump<'a>,
    ) -> Result<HostPlace<'h>, HostError> {
        let refused = HostError { ask: HostAsk::Place, why: HostWhy::Refused };
        match what {
            PlaceOf::File => cache.get_or_init(|| env?.shown_file(self.shown, bump.alloc()))
                .as_ref().map(|text| HostPlace::Text(text.as_str())).ok_or(refused),
            PlaceOf::ModulePath => module.map(HostPlace::Text).ok_or(refused),
            PlaceOf::Line | PlaceOf::Column => what.counted(self.text, u32_to_usize(self.at))
                .map(HostPlace::Number).ok_or(HostError { ask: HostAsk::Place, why: HostWhy::Unreadable }),
        }
    }
}

/// Thread-safe read-only expansion host used during Phase 2 of wave-batched parallel macro
/// expansion. Any file-reading `include*!` or unsupported/failing proc-macro sets `needs_serial`
/// so Phase 3 re-runs that single call sequentially on the main thread with the full [`Host`].
struct ParHost<'r, 's, 'a, S> {
    library_keys: &'r [Option<CrateItemKey>; 4],
    cfg: &'r Cfg<'a, 'a>,
    blaze_edition: Option<edition::BlazeEdition>,
    crate_env: Option<&'r crate::crate_env::CrateEnv<'a>>,
    file: ExpansionFile<'a>,
    krate: usize,
    shown: core::cell::OnceCell<Option<GuardedString<'a>>>,
    module_path: Option<&'r str>,
    sources: &'r S,
    bump: Bump<'a>,
    needs_serial: &'s core::cell::Cell<bool>,
}

fn host_env<'r, 'a>(
    env: Option<&'r crate::crate_env::CrateEnv<'a>>,
    cfg: &'r Cfg<'a, 'a>,
    name: &str,
) -> Result<Option<&'r str>, HostError> {
    let refused = HostError { ask: HostAsk::Env, why: HostWhy::Refused };
    let env = env.ok_or(refused)?;
    let read = |key: &str| env.get(key).map_err(|crate::crate_env::EnvUnknown| refused);
    let value = read(name)?;
    if value.is_none() && name == "STD_ENV_ARCH" && read("CARGO_CRATE_NAME")? == Some("std") {
        return Ok(cfg.atoms().iter().find_map(|&(k, v)| (k == "target_arch").then_some(v).flatten()));
    }
    Ok(value)
}

/// Unread predicates are false, as in lowering. Rendering failures refuse the host request.
fn host_cfg(cfg: &Cfg<'_, '_>, predicate: &TokenStream<'_>, alloc: Alloc<'_>) -> Result<bool, HostError> {
    let text = render_with(predicate, None, |_| None, &mut |_, _, _, _| {}, Option::<&mut GuardedVec<'_, Option<u32>>>::None, None, alloc)
        .map_err(|_| HostError { ask: HostAsk::Cfg, why: HostWhy::Refused })?;
    Ok(cfg.eval(&text).unwrap_or(false))
}

impl<'a, S: SourceTexts<'a>> ExpandCx for ParHost<'_, '_, 'a, S> {
    fn allows_library_macros(&self, krate: CrateItemKey) -> bool {
        self.library_keys.contains(&Some(krate))
    }

    fn env(&self, name: &str) -> Result<Option<&str>, HostError> {
        host_env(self.crate_env, self.cfg, name)
    }

    fn cfg(&self, predicate: &TokenStream<'_>) -> Result<bool, HostError> {
        host_cfg(self.cfg, predicate, self.bump.alloc())
    }

    fn cfg_version_enabled(&self) -> bool {
        self.cfg.cfg_version_enabled()
    }

    fn blaze_edition(&self) -> Option<edition::BlazeEdition> {
        self.blaze_edition
    }

    fn include(&self, _written: &str, _how: IncludeAs) -> Result<Included<'_>, HostError> {
        self.needs_serial.set(true);
        Err(HostError { ask: HostAsk::Include, why: HostWhy::Refused })
    }

    fn place(&self, what: PlaceOf) -> Result<HostPlace<'_>, HostError> {
        self.file.place(what, self.module_path, self.crate_env, &self.shown, self.bump)
    }

    fn run_proc_macro<'b>(&self, def: &MacroDefinition<'_>, call: ProcCall<'_>, alloc: Alloc<'b>) -> Result<Produced<'b>, HostError> {
        let Some(Ok(produced)) = self.sources.par_proc_macro(self.krate, def, call, alloc) else {
            self.needs_serial.set(true);
            return Err(REFUSED);
        };
        // If a workspace member proc-macro read a file outside its package (D111), re-run
        // sequentially in Phase 3 so `file_left_reads` files the exact warning in call order.
        if let Some(env) = self.crate_env {
            let seen = env.seen();
            let left = produced.reads.list().iter().any(|read| {
                read.kind == blaze_expand::ReadKind::ProcMacro
                    && produced.reads.subject(read).strip_prefix("file:").map_or(false, |p| seen.left_package(p))
            });
            if left {
                self.needs_serial.set(true);
                return Err(REFUSED);
            }
        }
        Ok(produced)
    }
}

impl<'r, 'a, 'rp, 'p: 'a, S: SourceTexts<'a>> FillCx<'r, 'a, 'rp, 'p, S> {
    /// Expands a deterministic wave of simultaneously-ready macro calls. When `requests.len() >= 2`
    /// and a thread-safe `parallel_bump` with `par_workers > 1` is available, runs the pure
    /// expansion/rendering/outlining/lowering phase concurrently across workers via `par.map`,
    /// then commits all results into `Run` sequentially in exact `requests` order (rule 25).
    fn expand_batch<P: Par>(&self, requests: &[(ItemKey, Def)], par: &P, opts: &ResolveOpts<'a>) {
        let parallel = opts.body_workers(par);
        let par_bump = match opts.parallel_bump {
            Some(pb) if opts.par_workers > 1 && requests.len() >= 2 => pb,
            Some(_) | None => {
                for &(call, def) in requests {
                    self.expand_call(call, def, parallel);
                }
                return;
            }
        };
        (self.mark)(crate::task::Stage::Expand);
        let home = self.base.alloc;
        let crate_env = self.base.sources.crate_env(self.base.index);
        let own_proc_key = self.base.sources.proc_macro_key(self.base.index);
        let attr_plant = self.base.sources.attr_plant();
        let attr_order = self.base.sources.attr_order();

        // Phase 1: snapshot read-only inputs and handle `base.built.ask` / `seen` / proc-macro
        // caller warm-up sequentially on the main thread before any worker starts.
        let mut prepared: GuardedVec<'a, PrepCall<'_, 'a>> = GuardedVec::with_capacity_in(requests.len(), home);
        {
            if !self.run.shadowed_init.0.load(Ordering::Acquire) {
                let mut shadowed_w = self.run.shadowed_macros.0.write();
                if !shadowed_w.initialized {
                    shadowed_w.names.reserve(self.base.tables.macros.len().saturating_add(self.run.tables.macros_len()));
                    for m in self.base.tables.macros.values() {
                        if !matches!(m.body, MacroBody::BuiltinFn(b) if b == m.name) {
                            shadowed_w.names.push(m.name);
                        }
                    }
                    self.run.tables.for_each_macro(|m| {
                        if !matches!(m.body, MacroBody::BuiltinFn(b) if b == m.name) {
                            shadowed_w.names.push(m.name);
                        }
                    });
                    shadowed_w.names.sort_unstable();
                    shadowed_w.names.dedup();
                    shadowed_w.initialized = true;
                    self.run.shadowed_init.0.store(true, Ordering::Release);
                }
            }
            let allow_user_macros = !blaze_expand::denies_rust_macros(self.base.blaze_edition);
            let mut proc_warmed = false;
            // Prepares retains both successes and compile failures. Lex failures precede
            // that cache, so share those within this wave and report them per call at commit.
            let mut lex_failures: HashMap<ItemKey, &'a ExpandNote<'a>, _> = HashMap::new_in(home);
            for &(call, def) in requests {
                if def == crate::cells::KEEP_ITEM || def == crate::cells::PROC_MACRO_HARNESS {
                    prepared.push(PrepCall::Serial);
                    continue;
                }
                let Some(src) = self.base.tables.calls.get(&call).copied().or_else(|| self.run.tables.get_call(call)) else {
                    prepared.push(PrepCall::Serial);
                    continue;
                };
                let def_key = def.key;
                let mac_opt = self.run.tables.get_macro(def_key).or_else(|| self.base.own_macro(def_key));
                let (mac, from_dep, def_krate, def_edition, runner) = match mac_opt {
                    Some(mac) => (Some(mac), false, self.base.key, self.base.edition, own_proc_key),
                    None => match self.base.built.of(def_key) {
                        Some(other) => {
                            let mac = other.macro_of(def_key);
                            (mac, true, other.key(), other.edition(), other.proc_key())
                        }
                        None => (None, false, self.base.key, self.base.edition, None),
                    },
                };
                let Some(mac) = mac else {
                    prepared.push(PrepCall::Serial);
                    continue;
                };
                if matches!(mac.body, MacroBody::BuiltinFn("include" | "include_str" | "include_bytes")) {
                    prepared.push(PrepCall::Serial);
                    continue;
                }
                let Some(file_idx) = usize::try_from(src.loc.file).ok() else {
                    prepared.push(PrepCall::Serial);
                    continue;
                };
                let Some(file) = self.run.files.get(file_idx) else {
                    prepared.push(PrepCall::Serial);
                    continue;
                };
                let (in_block, made_path) = self.run.made
                    .get_with(shard_of_item_key(src.module), &src.module, |m| {
                        (m.origin.is_block(), m.path)
                    })
                    .map_or((false, None), |(b, p)| (b, Some(p)));
                let module_path: Option<&str> = match self.base.tree.by_key.get(&src.module) {
                    Some(&i) => self.base.tree.modules.get(i).map(|m| m.path.as_str()),
                    None => made_path,
                };
                if allow_user_macros && !proc_warmed && matches!(mac.body, MacroBody::Proc { .. }) && runner.is_some() {
                    if let Ok(proc_def) = definition_of_in(mac, def_krate, runner, def_edition, src.kind, home) {
                        self.base.sources.prepare_par_proc(self.base.index, &proc_def);
                        proc_warmed = true;
                    }
                }
                let allow_declarative = allow_user_macros || self.base.library_keys.contains(&Some(def_krate));
                let definition = if allow_declarative && matches!(mac.body, MacroBody::Rules(_) | MacroBody::Macro2 { .. }) {
                    let cache = self.run.prepares;
                    // Both lookup and insertion can return an entry from a different sysroot.
                    let reusable = |kept: Kept<'_>| allow_user_macros || kept.def().is_library_macro();
                    // Match serial expansion: preparing a library macro must not skip
                    // diagnostics for a Blaze block call that previously ran as written.
                    if allow_user_macros && in_block && src.kind == CallShape::FnLike && skip_block_call(cache, def_key, mac.body, src.input) {
                        WaveDefinition::Skipped
                    } else if let Some(kept) = cache.get(def_key) {
                        if reusable(kept) { WaveDefinition::Declarative(kept) } else { WaveDefinition::Written }
                    } else if let Some(&why) = lex_failures.get(&def_key) {
                        WaveDefinition::Failed(why)
                    } else {
                        match self.base.keep_declarative(cache, def_key, mac, def_krate, runner, def_edition, src.kind) {
                            Ok(kept) if reusable(kept) => WaveDefinition::Declarative(kept),
                            Ok(_) => WaveDefinition::Written,
                            Err(why) => {
                                let why: &'a ExpandNote<'a> = self.base.bump.alloc_val(why);
                                lex_failures.insert(def_key, why);
                                WaveDefinition::Failed(why)
                            }
                        }
                    }
                } else {
                    WaveDefinition::Written
                };
                prepared.push(PrepCall::Parallel(ParCallInput {
                    call,
                    def_key,
                    definition,
                    src,
                    mac,
                    from_dep,
                    def_krate,
                    def_edition,
                    runner,
                    file: ExpansionFile::new(file, src.loc.offset),
                    module_path,
                    in_block,
                }));
            }
        }

        // Phase 2: expand, render, outline, and lower all parallelizable calls concurrently.
        let mut results: GuardedVec<'a, ParCallResult<'a>> = GuardedVec::with_capacity_in(prepared.len(), home);
        {
            let prepared = prepared.as_slice();
            let shadowed_r = self.run.shadowed_macros.0.read();
            let base_shadowed_slice = shadowed_r.names.as_slice();
            let base = ParExpansionCx {
                library_keys: self.base.library_keys,
                index: self.base.index,
                key: self.base.key,
                edition: self.base.edition,
                blaze_edition: self.base.blaze_edition,
                recursion_limit: self.base.root.head.recursion_limit,
                #[cfg(feature = "build-script")]
                script: self.base.script,
                cfg: self.base.cfg,
                tree: self.base.tree,
                tools: self.base.root.tools.as_slice(),
                procs: self.base.expansion_procs(),
                harness_module: self.base.proc_macro.then_some(self.base.root.head.root_module),
                sources: self.base.sources,
                kept: self.base.kept,
                attr_plant,
                attr_order,
            };
            par.map(
                prepared.len(),
                |idx| {
                    let Some(PrepCall::Parallel(input)) = prepared.get(idx) else {
                        return ParCallResult::Serial;
                    };
                    crate::task::Scratch::run(&|work| par.call_scratch(work), Arena::of(par_bump), |scratch| {
                        expand_one_par(&base, input, crate_env, base_shadowed_slice, scratch, par_bump)
                    })
                },
                &mut results,
            );
        }

        // Phase 3: commit sequentially in exact deterministic `requests` order, re-running any
        // call that hit `Serial` or whose eager-builtin lookup was shadowed by an earlier call in
        // the same wave (rule 25).
        #[cfg(feature = "build-script")]
        let script_missing = self.base.script.is_none();
        #[cfg(not(feature = "build-script"))]
        let script_missing = true;
        let out_dir_unknown = script_missing
            && crate_env.map_or(false, |e| e.get("OUT_DIR") == Err(crate::crate_env::EnvUnknown));
        let mut new_macros = guard(Set::<&'a str>::new(), home);
        let mut any_extra_macro = false;
        for ((&(call, def), prep), res) in requests.iter().zip(prepared.iter()).zip(results) {
            let shadowed_conflict = match &res {
                ParCallResult::Serial => true,
                ParCallResult::Empty { eager_checked, .. }
                | ParCallResult::Failed { eager_checked, .. }
                | ParCallResult::Ready { eager_checked, .. } => {
                    !eager_checked.is_empty()
                        && (any_extra_macro
                            || eager_checked.iter().any(|name| new_macros.0.contains(name)))
                }
            };
            if shadowed_conflict {
                let before_macros = self.run.tables.macros_len();
                self.expand_call(call, def, parallel);
                if self.run.tables.macros_len() > before_macros {
                    any_extra_macro = true;
                }
                continue;
            }
            if let PrepCall::Parallel(in_call) = prep {
                if in_call.from_dep {
                    if let Some(asked) = self.base.built.asked {
                        asked.ask_macro(in_call.def_key, Some(in_call.mac));
                    }
                }
                let call_seen = match &res {
                    ParCallResult::Empty { called_seen, .. } => *called_seen,
                    ParCallResult::Failed { .. } | ParCallResult::Ready { .. } => true,
                    ParCallResult::Serial => false,
                };
                if call_seen {
                    (self.seen)(in_call.def_key, in_call.src.input);
                }
            }
            match res {
                ParCallResult::Serial => {}
                ParCallResult::Empty { notes, kept, .. } => {
                    self.base.kept.commit(kept);
                    if !notes.is_empty() {
                        self.run.extend_notes(notes);
                    }
                    let expansion = Expansion::from_decls(guard(DeclsBuilder::new(), home), None, self.base.bump);
                    self.run.expansions.insert(shard_of_item_key(call), call, expansion);
                }
                ParCallResult::Failed { notes, last, env_first, kept, .. } => {
                    self.base.kept.commit(kept);
                    if !notes.is_empty() {
                        self.run.extend_notes(notes);
                    }
                    let src = self.base.tables.calls.get(&call).copied().or_else(|| self.run.tables.get_call(call));
                    let refused = crate::refused::Refused::of(src.map(|s| (s.module, s.name)), env_first, out_dir_unknown);
                    let expansion = Expansion::from_refusal(refused, last.map(|n| (n, env_first)), self.base.bump);
                    self.run.expansions.insert(shard_of_item_key(call), call, expansion);
                }
                ParCallResult::Ready { src, decls, made, column, out, mods, mut bodies, tokens, synthetic_blocks, notes, kept, .. } => {
                    self.base.kept.commit(kept);
                    if !notes.is_empty() {
                        self.run.extend_notes(notes);
                    }
                    for (_, m) in out.macros.iter() {
                        if !matches!(m.body, MacroBody::BuiltinFn(b) if b == m.name) {
                            with alloc = home { new_macros.0.insert(m.name); }
                        }
                    }
                    let before_macros = self.run.tables.macros_len();
                    let made_text = made.text;
                    let dir = self.run.tables.included_dir(call);
                    for body in bodies.iter_mut() { body.included_dir = dir; }
                    if !mods.is_empty() {
                        let place = Made {
                            text: made_text,
                            outline: &made.outline,
                            at: Where::Expansion(src.loc),
                            place: At::Expansion(call),
                            dir,
                            written: src.written,
                            copies: None,
                            marks: column.map(|col| crate::crate_roots::TextMarks { text: made_text, column: col }),
                            tokens: FragmentTokens::from_option(tokens),
                            synthetic_blocks: &synthetic_blocks,
                        };
                        // The hook hands an arena (23f3e85b72); `make_modules` stays
                        // allocator-general and takes the downgrade. Kept: the crate's own bump,
                        // as `expand_decls`'s.
                        let mut work = |s: Arena<'_>| {
                            make_modules(self.base, self.run, src.module, &mods, place, src.depth.saturating_add(1), &mut bodies, s.alloc());
                        };
                        if (self.scratch)(&mut work) == crate::task::Scratch::Kept {
                            work(Arena::of(self.base.bump));
                        }
                    }
                    add_lowered(self.run, call, At::Expansion(call), dir, out);
                    if let Some(tok) = tokens.filter(|_| !bodies.is_empty()) {
                        let writer = Some(HeldBodyWriter { call, made });
                        let deferred = || tok;
                        if self.base.blocks == BlocksAt::Held && bodies.len() < 8 {
                            crate::task::Scratch::run(self.scratch, Arena::of(self.base.bump), |s| {
                                blocks_of(self.base, self.run, &bodies, writer, s.alloc(), Some(&deferred), parallel);
                            });
                        } else {
                            blocks_of(self.base, self.run, &bodies, writer, home, Some(&deferred), parallel);
                        }
                    }
                    if (!mods.is_empty() || !bodies.is_empty())
                        && self.run.tables.macros_len() > before_macros
                    {
                        any_extra_macro = true;
                    }
                    let expansion = Expansion::from_decls(decls, Some(made), self.base.bump);
                    self.run.expansions.insert(shard_of_item_key(call), call, expansion);
                }
            }
        }
        (self.mark)(crate::task::Stage::Solve);
    }
}

/// Pure, thread-safe expansion of one macro call during Phase 2 of wave-batched expansion.
fn expansion_keyable(body: MacroBody<'_>, shape: CallShape, runner: Option<CrateItemKey>) -> bool {
    match body {
        MacroBody::Rules(_) | MacroBody::Macro2 { .. } => true,
        MacroBody::BuiltinDerive { .. } => shape == CallShape::Derive,
        MacroBody::Proc { .. } => runner.is_some(),
        MacroBody::BuiltinFn(_) | MacroBody::BuiltinOther(_) => false,
    }
}

fn kept_call_key(
    kept: &crate::expansions::KeptExpansions<'_, '_>,
    own_key: blaze_expand::CallKey,
    def: &MacroDefinition<'_>,
    call: &Call<'_>,
) -> blaze_expand::CallKey {
    match kept.planted() {
        crate::expansions::Planted::None => own_key,
        crate::expansions::Planted::KeyWithoutTheDefinition => {
            blaze_expand::call_key_of(blaze_expand::MacroContent(ContentId([0; 32])), def.site(), call)
        }
    }
}

fn is_format_args(body: MacroBody<'_>) -> bool {
    matches!(body, MacroBody::BuiltinFn(name) if matches!(
        BuiltinFn::of_library(name),
        Some(BuiltinFn::FormatArgs | BuiltinFn::FormatArgsNl | BuiltinFn::ConstFormatArgs)
    ))
}

// Only the definition text and call input count here. Following dependency callees instead
// can lose written block ordinals (see tests/blocks.rs for format! and assert_eq!).
fn skip_block_call(cache: &Prepares<'_>, key: ItemKey, body: MacroBody<'_>, input: &str) -> bool {
    let may_declare = match body {
        MacroBody::Rules(rules) => cache.may_declare(key, &[rules]),
        MacroBody::Macro2 { params, body } => cache.may_declare(key, &[params.unwrap_or(""), body]),
        MacroBody::BuiltinFn(name) => return skip_block_builtin(name, input),
        MacroBody::BuiltinDerive { .. } | MacroBody::BuiltinOther(_) | MacroBody::Proc { .. } => return false,
    };
    !may_declare && !blaze_zir::nested::may_declare(input)
}

fn skip_block_builtin(name: &str, input: &str) -> bool {
    // Literal builtins never transcribe their input. Leave even eager file reads to body lowering.
    if LITERAL_BUILTINS.contains(&name) {
        return true;
    }
    let may_declare = match BuiltinFn::of_library(name) {
        Some(BuiltinFn::Include | BuiltinFn::GlobalAsm) => true,
        // A supplied message writes a nested panic! or const_format_args! in a block.
        Some(BuiltinFn::Assert) => input.contains(','),
        Some(BuiltinFn::Panic | BuiltinFn::Unreachable) => !input.trim().is_empty(),
        Some(BuiltinFn::FormatArgs | BuiltinFn::FormatArgsNl | BuiltinFn::ConstFormatArgs) => {
            return !blaze_zir::nested::may_declare_format_args(input);
        }
        Some(
            BuiltinFn::Concat | BuiltinFn::ConcatBytes | BuiltinFn::Stringify | BuiltinFn::Cfg
            | BuiltinFn::Env | BuiltinFn::OptionEnv | BuiltinFn::IncludeStr | BuiltinFn::IncludeBytes
            | BuiltinFn::Line | BuiltinFn::Column | BuiltinFn::File | BuiltinFn::ModulePath
            | BuiltinFn::CompileError | BuiltinFn::Asm | BuiltinFn::NakedAsm | BuiltinFn::CfgSelect
            | BuiltinFn::TraceMacros | BuiltinFn::LogSyntax | BuiltinFn::PatternType
        ) | None => false,
    };
    !may_declare && !blaze_zir::nested::may_declare(input)
}

/// Read-only wave inputs. Keep the crate-local allocator handles in Base on the
/// publishing thread, and pass only the shared bump to workers.
struct ParExpansionCx<'r, 'a, S> {
    library_keys: &'r [Option<CrateItemKey>; 4],
    index: usize,
    key: CrateItemKey,
    edition: Edition,
    blaze_edition: Option<edition::BlazeEdition>,
    recursion_limit: u32,
    #[cfg(feature = "build-script")]
    script: Option<OutputsRef<'a>>,
    cfg: &'r Cfg<'a, 'a>,
    tree: &'r Tree<'a, 'a>,
    tools: &'r [&'a str],
    procs: ProcDecls<'a>,
    harness_module: Option<ItemKey>,
    sources: &'r S,
    kept: &'r crate::expansions::KeptExpansions<'r, 'a>,
    attr_plant: AttrPlant,
    attr_order: AttrOrder,
}

/// Working temporaries live in per-worker scratch. Outputs live in the shared bump.
fn expand_one_par<'a, S: SourceTexts<'a>>(
    base: &ParExpansionCx<'_, 'a, S>,
    in_call: &ParCallInput<'_, 'a>,
    crate_env: Option<&crate::crate_env::CrateEnv<'a>>,
    base_shadowed: &[&'a str],
    scratch: Arena<'_>,
    par_bump: Bump<'a>,
) -> ParCallResult<'a> {
    use crate::expansions::{KeptPar, Lookup};

    let alloc = scratch.alloc();
    let par_alloc = par_bump.alloc();
    let call = in_call.call;
    let src = in_call.src;
    let mac = in_call.mac;
    let edition = base.edition;
    let attr_plant = base.attr_plant;
    let mut notes: GuardedVec<'a, NamesNote<'a>> = GuardedVec::new_in(par_alloc);
    let mut last: Option<ExpandNote<'a>> = None;
    let eager_checked_cell: core::cell::RefCell<GuardedVec<'a, &'a str>> = core::cell::RefCell::new(GuardedVec::new_in(par_alloc));
    let refused_env = crate::refused::EnvRefusal::new_in(par_bump);
    let pending = core::cell::Cell::new(KeptPar::None);

    let format_args_builtin = is_format_args(mac.body);

    let fail_with = |note_val: ExpandNote<'a>, notes: &mut GuardedVec<'a, NamesNote<'a>>, last: &mut Option<ExpandNote<'a>>, eager_checked: GuardedVec<'a, &'a str>| {
        *last = Some(note_val);
        notes.push(NamesNote::Expand { call, at: Some(src.loc), note: note_val });
        ParCallResult::Failed { kept: pending.get(), notes: core::mem::replace(notes, GuardedVec::new_in(par_alloc)), last: *last, env_first: refused_env.first(), eager_checked }
    };

    let written;
    let def: Kept<'_> = match in_call.definition {
        WaveDefinition::Skipped => {
            return ParCallResult::Empty { kept: pending.get(), notes, eager_checked: eager_checked_cell.into_inner(), called_seen: false };
        }
        WaveDefinition::Declarative(kept) => kept,
        WaveDefinition::Failed(why) => return fail_with(*why, &mut notes, &mut last, eager_checked_cell.into_inner()),
        WaveDefinition::Written if src.kind == CallShape::FnLike && in_call.in_block
            && matches!(mac.body, MacroBody::BuiltinFn(name) if skip_block_builtin(name, src.input)) =>
        {
            return ParCallResult::Empty { kept: pending.get(), notes, eager_checked: eager_checked_cell.into_inner(), called_seen: false };
        }
        WaveDefinition::Written => match definition_of_in(mac, in_call.def_krate, in_call.runner, in_call.def_edition, src.kind, par_alloc) {
            Ok(def) => {
                written = def.with_library_macro(base.library_keys.contains(&Some(in_call.def_krate)));
                Kept::Written(&written)
            }
            Err(ExpandNote::NoDefinition { .. }) if matches!(mac.body, MacroBody::Proc { .. }) && in_call.runner.is_none() => {
                return fail_with(ExpandNote::ProcModule { macro_name: mac.name, why: ProcUnusable::NoRunner }, &mut notes, &mut last, eager_checked_cell.into_inner());
            }
            Err(why) => return fail_with(why, &mut notes, &mut last, eager_checked_cell.into_inner()),
        },
    };

    let mut input = match src.tokens {
        crate::nested_input::CallTokens::Expansion(tokens) => match tokens.copy_in(alloc) {
            Ok(stream) => stream,
            Err(error) => {
                return fail_with(ExpandNote::Expand { macro_name: mac.name, error: ExpandError::Stream { stream: None, error } }, &mut notes, &mut last, eager_checked_cell.into_inner());
            }
        },
        crate::nested_input::CallTokens::Refused(error) => {
            return fail_with(ExpandNote::NestedInput { macro_name: mac.name, error }, &mut notes, &mut last, eager_checked_cell.into_inner());
        }
        crate::nested_input::CallTokens::Text => match src.kind {
            CallShape::FnLike => match blaze_expand::lex_inside(src.input, edition, alloc) {
                Ok(stream) => stream,
                Err(error) => return fail_with(ExpandNote::Lex { macro_name: mac.name, what: Lexed::Input, error }, &mut notes, &mut last, eager_checked_cell.into_inner()),
            },
            CallShape::Attr | CallShape::Derive => match lex(src.input, edition, alloc) {
                Ok(stream) => stream,
                Err(error) => return fail_with(ExpandNote::Lex { macro_name: mac.name, what: Lexed::Input, error }, &mut notes, &mut last, eager_checked_cell.into_inner()),
            },
        },
    };

    let cfg_atom = |name: &str, value: Option<&str>| base.cfg.has_atom(name, value);
    let keyed = base.kept.keeps() && expansion_keyable(mac.body, src.kind, in_call.runner);
    let mut asked = blaze_expand::kept::Asked::new_in(alloc);
    let mut asked_fits = true;
    let atom = &mut |name: &str, value: Option<&str>| {
        let answer = cfg_atom(name, value);
        if keyed && asked.push(name, value, answer).is_err() {
            asked_fits = false;
        }
        Ok::<bool, Infallible>(answer)
    };
    let (args, item): (Option<TokenStream<'_>>, TokenStream<'_>);
    let derive_facts;
    let call_of = match src.kind {
        CallShape::FnLike => {
            let site = match src.tokens {
                crate::nested_input::CallTokens::Expansion(tokens) => match tokens.start.checked_sub(1).and_then(|open| usize::try_from(open).ok()) {
                    Some(open) => match CallSite::before_open(tokens.of.stream, open, &mut input, edition) {
                        Ok(site) => site,
                        Err(error) => return fail_with(ExpandNote::Expand { macro_name: mac.name, error: ExpandError::Stream { stream: None, error } }, &mut notes, &mut last, eager_checked_cell.into_inner()),
                    },
                    None => CallSite::root(edition),
                },
                crate::nested_input::CallTokens::Text | crate::nested_input::CallTokens::Refused(_) => CallSite::root(edition),
            };
            Call::fn_like(&input, site)
        }
        CallShape::Attr if src.implicit => {
            let made = match ItemAttrs::new(input).with_cfg_version(base.cfg.cfg_version_enabled()).implicit_call(atom) {
                Ok(made) => made,
                Err(error) => return fail_with(ExpandNote::ItemAttrs { macro_name: mac.name, error }, &mut notes, &mut last, eager_checked_cell.into_inner()),
            };
            let site = made.call_site(edition);
            (args, item) = (made.args, made.item);
            Call::attr(args.as_ref(), &item, site)
        }
        CallShape::Attr => {
            let named = match lex(src.name, edition, alloc) {
                Ok(stream) => stream,
                Err(error) => return fail_with(ExpandNote::Lex { macro_name: mac.name, what: Lexed::Path, error }, &mut notes, &mut last, eager_checked_cell.into_inner()),
            };
            let mut walk = ItemAttrs::new(input).with_cfg_version(base.cfg.cfg_version_enabled());
            let attr = loop {
                match walk.next(atom) {
                    Ok(NextAttr::Call { path, attr })
                        if match attr_plant {
                            AttrPlant::None => walk.attr_is(attr.start..attr.end, &named),
                            AttrPlant::Spelling => same_spelling(&path, src.name),
                        } =>
                    {
                        break attr;
                    }
                    Ok(NextAttr::Call { .. }) => {}
                    Ok(NextAttr::Removed | NextAttr::End) => {
                        return fail_with(ExpandNote::AttrNotFound { name: src.name }, &mut notes, &mut last, eager_checked_cell.into_inner());
                    }
                    Err(error) => return fail_with(ExpandNote::ItemAttrs { macro_name: mac.name, error }, &mut notes, &mut last, eager_checked_cell.into_inner()),
                }
            };
            let made = match walk.attr_call(attr) {
                Ok(made) => made,
                Err(error) => return fail_with(ExpandNote::ItemAttrs { macro_name: mac.name, error: ItemAttrsError::Stream(error) }, &mut notes, &mut last, eager_checked_cell.into_inner()),
            };
            let site = made.call_site(edition);
            (args, item) = (made.args, made.item);
            Call::attr(args.as_ref(), &item, site)
        }
        CallShape::Derive => {
            let mut derives = match ItemAttrs::new(input).with_cfg_version(base.cfg.cfg_version_enabled()).derives(atom) {
                Ok(Some(derives)) => derives,
                Ok(None) => return ParCallResult::Empty { kept: pending.get(), notes, eager_checked: eager_checked_cell.into_inner(), called_seen: true },
                Err(error) => return fail_with(ExpandNote::ItemAttrs { macro_name: mac.name, error }, &mut notes, &mut last, eager_checked_cell.into_inner()),
            };
            let named = match lex(src.name, edition, alloc) {
                Ok(stream) => stream,
                Err(error) => return fail_with(ExpandNote::Lex { macro_name: mac.name, what: Lexed::Path, error }, &mut notes, &mut last, eager_checked_cell.into_inner()),
            };
            let Some((used_at, used)) = derives.uses.iter().enumerate().find(|(_, u)| match attr_plant {
                AttrPlant::None => blaze_expand::same_path(&u.tokens, 0..u.tokens.len(), &named, 0..named.len()),
                AttrPlant::Spelling => same_spelling(&u.path, src.name),
            }) else {
                return fail_with(ExpandNote::AttrNotFound { name: src.name }, &mut notes, &mut last, eager_checked_cell.into_inner());
            };
            derive_facts = derives.facts(used);
            let site = match derives.call_site(used_at, edition) {
                Ok(site) => site,
                Err(error) => return fail_with(ExpandNote::ItemAttrs { macro_name: mac.name, error: ItemAttrsError::Stream(error) }, &mut notes, &mut last, eager_checked_cell.into_inner()),
            };
            item = derives.input;
            Call::derive(&item, derive_facts, site)
        }
    };

    let own_key = blaze_expand::call_key(def.def(), &call_of);
    let call_key = keyed.then(|| kept_call_key(base.kept, own_key, def.def(), &call_of));
    let needs_serial = core::cell::Cell::new(false);
    let par_host = || ParHost {
        library_keys: base.library_keys,
        cfg: base.cfg,
        blaze_edition: base.blaze_edition,
        crate_env,
        file: in_call.file,
        krate: base.index,
        shown: core::cell::OnceCell::new(),
        module_path: in_call.module_path,
        sources: base.sources,
        bump: par_bump,
        needs_serial: &needs_serial,
    };
    let mut found = None;
    if let Some(key) = call_key {
        // A cache hit skips expand_prepared, including its caller-edition check.
        if let Err(error) = blaze_expand::check_macro_allowed_for_cx(def.def(), &par_host()) {
            return fail_with(ExpandNote::Expand { macro_name: mac.name, error }, &mut notes, &mut last, eager_checked_cell.into_inner());
        }
        match base.kept.lookup(key, mac.name, cfg_atom, |expansion| {
            expansion.reads.askable().ok()?;
            #[cfg(feature = "build-script")]
            let held = match base.script {
                Some(out) => expansion.reads.hold(&crate::refused::Watched::new(par_host(), None).script(out), edition, alloc),
                None => expansion.reads.hold(&par_host(), edition, alloc),
            };
            #[cfg(not(feature = "build-script"))]
            let held = expansion.reads.hold(&par_host(), edition, alloc);
            held.ok().map(|held| held == blaze_expand::Held::Holds)
        }, alloc) {
            Lookup::Missing => {}
            Lookup::Moved => pending.set(KeptPar::Moved),
            Lookup::Found { earlier_idx, expansion } => {
                if let Err(error) = blaze_expand::check_generated_macros(expansion.nested.as_slice(), base.blaze_edition) {
                    return fail_with(ExpandNote::Expand { macro_name: mac.name, error }, &mut notes, &mut last, eager_checked_cell.into_inner());
                }
                pending.set(KeptPar::Found { key, earlier_idx });
                found = Some(expansion);
            }
            Lookup::Serial => return ParCallResult::Serial,
        }
    }
    let expansion = if let Some(expansion) = found {
        expansion
    } else {
    let shadowed = |name: &str| {
        eager_checked_cell.borrow_mut().push(par_bump.alloc_str(name));
        base_shadowed.binary_search(&name).is_ok()
    };
    let nested_at = DefAt {
        site: DefSite { krate: in_call.def_krate, module: None },
        edition: in_call.def_edition,
        export: Export::Exported,
        local_inner: LocalInner::No,
        transparency: None,
    };
    let eager = EagerDriver {
        macro_name: mac.name,
        limit: eager_limit(base.recursion_limit, src.depth.saturating_add(1)),
        def_at: nested_at,
        shadowed: &shadowed,
        opaque_template: in_call.in_block && format_args_builtin,
        keep: par_bump,
        alloc,
    };
    let watched = crate::refused::Watched::new(par_host(), Some(&refused_env));
    #[cfg(feature = "build-script")]
    let expanded = match base.script {
        Some(out) => eager.expand(def, &call_of, &watched.script(out)),
        None => eager.expand(def, &call_of, &watched),
    };
    #[cfg(not(feature = "build-script"))]
    let expanded = eager.expand(def, &call_of, &watched);
    if needs_serial.get() {
        return ParCallResult::Serial;
    }
    let expansion = match expanded {
        Ok(expansion) => expansion,
        Err(why) => {
            if matches!(why, ExpandNote::Expand { error: ExpandError::Host(HostError { ask: HostAsk::ProcMacro, .. }), .. }) {
                return ParCallResult::Serial;
            }
            return fail_with(why, &mut notes, &mut last, eager_checked_cell.into_inner());
        }
    };
    if base.kept.keeps() {
        pending.set(crate::expansions::encode(
            call_key, matches!(pending.get(), KeptPar::Moved), &asked, asked_fits,
            &expansion, def.def(), &call_of, scratch, par_bump,
        ));
    }
    expansion
    };

    if let Some(failed) = blaze_expand::Failed::of(&expansion, par_bump) {
        return fail_with(ExpandNote::Failed { path: src.name, implicit: src.implicit, failed }, &mut notes, &mut last, eager_checked_cell.into_inner());
    }
    for diagnostic in expansion.diagnostics.iter() {
        let diag_note = ExpandNote::Diagnostic { macro_name: mac.name, diagnostic: *diagnostic };
        last = Some(diag_note);
        notes.push(NamesNote::Expand { call, at: Some(src.loc), note: diag_note });
    }

    let here = base.key;

    let nested_words;
    let mut aligned;
    let written_input = match (call_of.kind, src.tokens) {
        (CallKind::FnLike { .. }, crate::nested_input::CallTokens::Expansion(tokens)) => {
            nested_words = tokens.written(alloc);
            Some(nested_words.as_slice())
        }
        (CallKind::FnLike { .. }, _) => None,
        (CallKind::Attr { item, .. } | CallKind::Derive { item, .. }, crate::nested_input::CallTokens::Expansion(tokens)) => {
            let whole = match tokens.copy_in(alloc) {
                Ok(whole) => whole,
                Err(error) => {
                    return fail_with(ExpandNote::Expand { macro_name: mac.name, error: ExpandError::Stream { stream: None, error } }, &mut notes, &mut last, eager_checked_cell.into_inner());
                }
            };
            let words = tokens.written(alloc);
            aligned = blaze_expand::origin_column::align_suffix(item, &whole, alloc);
            for at in aligned.iter_mut() {
                *at = at.and_then(|pos| usize::try_from(pos).ok().and_then(|ix| words.get(ix).copied().flatten()));
            }
            Some(aligned.as_slice())
        }
        (CallKind::Attr { item, .. } | CallKind::Derive { item, .. }, _) => {
            let written = match lex(src.input, edition, alloc) {
                Ok(stream) => stream,
                Err(error) => return fail_with(ExpandNote::Lex { macro_name: mac.name, what: Lexed::Input, error }, &mut notes, &mut last, eager_checked_cell.into_inner()),
            };
            aligned = blaze_expand::origin_column::align_suffix(item, &written, alloc);
            Some(aligned.as_slice())
        }
    };

    let mut placed: GuardedVec<'_, (u32, u32, u32)> = GuardedVec::with_capacity_in(expansion.tokens.len(), alloc);
    let mut roots: GuardedVec<'_, (u32, CrateItemKey)> = GuardedVec::new_in(alloc);
    let mut too_large = false;
    let mut words: GuardedVec<'_, Option<u32>> = GuardedVec::with_capacity_in(expansion.tokens.len(), alloc);
    let mut token_rec = TokenRecorder::with_capacity_in(expansion.tokens.len(), edition, alloc);
    let rendered = render_with(
        &expansion.tokens,
        Some(here),
        |at| expansion.non_transparent_mark(at).map(|mark| mark.site.krate),
        &mut |token, start, end, root| match (u32::try_from(token), u32::try_from(start), u32::try_from(end), u32::try_from(placed.len())) {
            (Ok(token), Ok(start), Ok(end), Ok(place)) => {
                if let Some(root) = root {
                    roots.push((place, root));
                }
                placed.push((start, end, token));
            }
            (Err(_), _, _, _) | (_, Err(_), _, _) | (_, _, Err(_), _) | (_, _, _, Err(_)) => too_large = true,
        },
        Some(&mut words),
        Some(&mut token_rec),
        alloc,
    );
    let rendered = match rendered {
        Ok(rendered) => rendered,
        Err(foreign) => return fail_with(ExpandNote::ForeignDollarCrate { macro_name: mac.name, krate: foreign.krate }, &mut notes, &mut last, eager_checked_cell.into_inner()),
    };
    if too_large {
        return fail_with(ExpandNote::NestedInput { macro_name: mac.name, error: crate::nested_input::NestedInputError::TooLarge }, &mut notes, &mut last, eager_checked_cell.into_inner());
    }

    let recorded_cols = token_rec.finish(rendered.as_str());
    let roots_written = roots_written_for(&roots, &expansion, here);
    let (slab, projected) = match outline_expansion(
        &expansion, &rendered, recorded_cols.as_ref(), &placed, edition, in_call.file.verification, alloc,
    ) {
        Ok(result) => result,
        Err(error) => return fail_with(
            expansion_outline_note(mac.name, error, par_bump),
            &mut notes,
            &mut last,
            eager_checked_cell.into_inner(),
        ),
    };
    let mut pre_block_items: Option<(GuardedString<'_>, GuardedVec<'_, crate::crate_roots::Copied>, GuardedVec<'_, u32>)> = None;
    if in_call.in_block && projected.has_surface_errors() {
        match crate::expanded_blocks::statements_as_items(rendered.as_str(), call, alloc) {
            Ok(None) => return ParCallResult::Empty { kept: pending.get(), notes, eager_checked: eager_checked_cell.into_inner(), called_seen: true },
            Ok(Some((items, copies, synthetic_blocks))) => {
                pre_block_items = Some((items, copies, synthetic_blocks));
            }
            Err(refused) => {
                let not_items = ExpandNote::NotItems { macro_name: mac.name, message: refused.message() };
                notes.push(NamesNote::Expand { call, at: Some(src.loc), note: not_items });
                return ParCallResult::Empty { kept: pending.get(), notes, eager_checked: eager_checked_cell.into_inner(), called_seen: true };
            }
        }
    }

    let input_index = match written_input {
        Some(map) => blaze_expand::origin_column::InputIndex::Aligned(map),
        None => blaze_expand::origin_column::InputIndex::AsWritten,
    };
    let shape = match src.kind {
        CallShape::FnLike => blaze_expand::origin_column::InputShape::Inside,
        CallShape::Attr | CallShape::Derive => blaze_expand::origin_column::InputShape::Whole,
    };
    let origin_column = crate::expansion_origins::column_of(
        call, &placed, &roots, &slab.0.file.origin_map, input_index, (&expansion.tokens, own_key.0), alloc,
    );
    drop(slab);
    let (rendered_text, text, made, column, moved_copies, synthetic_blocks): (
        &'a str,
        &'a str,
        &'a ExpansionText<'a>,
        Option<blaze_expand::origin_column::OriginsRef<'a>>,
        Option<GuardedVec<'_, crate::crate_roots::Copied>>,
        GuardedVec<'a, u32>,
    ) = if let Some((items_str, copies, syn_blocks)) = pre_block_items {
        let rendered_text: &'a str = keep(rendered.as_str(), par_bump);
        let items: &'a str = keep(items_str.as_str(), par_bump);
        let raw_origins = origin_column
            .and_then(|column| crate::expansion_origins::write_bytes(call, src.place, shape, src.name, src.implicit, &column, alloc));
        let raw_origins_ref: Result<&[u8], crate::expansion_origins::OriginsError> = raw_origins.as_deref().map_err(|&e| e);
        let raw_col = match crate::crate_roots::column_in(&raw_origins_ref) {
            Ok(col) => Some(col),
            Err(lost) if roots_written > 0 => {
                return fail_with(ExpandNote::RootsLost { macro_name: mac.name, lost }, &mut notes, &mut last, eager_checked_cell.into_inner());
            }
            Err(_) => None,
        };
        let origins: Result<&'a [u8], crate::expansion_origins::OriginsError> = match raw_col {
            Some(column) => match crate::crate_roots::remap(column, &copies, alloc) {
                Ok(moved) => crate::expansion_origins::write_bytes(call, src.place, shape, src.name, src.implicit, &moved, alloc)
                    .map(|bytes| &*par_bump.alloc_slice_copy(&bytes)),
                Err(error) if roots_written > 0 => {
                    return fail_with(ExpandNote::RootsLost { macro_name: mac.name, lost: crate::crate_roots::RootsLost::Column { error } }, &mut notes, &mut last, eager_checked_cell.into_inner());
                }
                Err(_) => Err(crate::expansion_origins::OriginsError::Rewritten { what: "a call's statements read as items" }),
            },
            None => Err(crate::expansion_origins::OriginsError::Rewritten { what: "a call's statements read as items" }),
        };
        let again: &'a ExpansionText<'a> = par_bump.alloc_val(ExpansionText::new(items, outline(items, edition, par_alloc), origins));
        let column = match (raw_col, again.column) {
            (Some(_), Ok(moved)) => Some(moved),
            (Some(_), Err(lost)) if roots_written > 0 => {
                return fail_with(ExpandNote::RootsLost { macro_name: mac.name, lost }, &mut notes, &mut last, eager_checked_cell.into_inner());
            }
            (None, _) | (Some(_), Err(_)) => None,
        };
        if let Some(error) = again.outline.errors().first() {
            let not_items = ExpandNote::NotItems { macro_name: mac.name, message: again.outline.message(error) };
            notes.push(NamesNote::Expand { call, at: Some(src.loc), note: not_items });
            return ParCallResult::Empty { kept: pending.get(), notes, eager_checked: eager_checked_cell.into_inner(), called_seen: true };
        }
        (rendered_text, items, again, column, Some(copies), GuardedVec::from_slice_in(&syn_blocks, par_alloc))
    } else {
        let rendered_text: &'a str = keep(rendered.as_str(), par_bump);
        let origins: Result<&'a [u8], crate::expansion_origins::OriginsError> = origin_column
            .and_then(|column| crate::expansion_origins::write_bytes(call, src.place, shape, src.name, src.implicit, &column, alloc))
            .map(|bytes| &*par_bump.alloc_slice_copy(&bytes));
        let rendered_outline = projected.copy_surface_outline(par_alloc);
        let made: &'a ExpansionText<'a> = par_bump.alloc_val(ExpansionText::new(rendered_text, rendered_outline, origins));
        let column = match made.column {
            Ok(column) => Some(column),
            Err(lost) if roots_written > 0 => {
                return fail_with(ExpandNote::RootsLost { macro_name: mac.name, lost }, &mut notes, &mut last, eager_checked_cell.into_inner());
            }
            Err(_) => None,
        };
        if let Some(error) = made.outline.errors().first() {
            let not_items = ExpandNote::NotItems { macro_name: mac.name, message: made.outline.message(error) };
            notes.push(NamesNote::Expand { call, at: Some(src.loc), note: not_items });
        }
        (rendered_text, rendered_text, made, column, None, GuardedVec::new_in(par_alloc))
    };

    let cached_tokens: core::cell::OnceCell<crate::nested_input::ExpansionTokens<'a>> = core::cell::OnceCell::new();
    let get_tokens = || -> crate::nested_input::ExpansionTokens<'a> {
        *cached_tokens.get_or_init(|| {
            let mut sealed = expansion.tokens.clone_in(par_alloc);
            sealed.seal(own_key.0);
            let sealed: &'a TokenStream<'a> = par_bump.alloc_val(sealed);
            let placed_home: &'a [(u32, u32, u32)] = par_bump.alloc_slice_copy(&placed);
            let words_home: &'a [Option<u32>] = par_bump.alloc_slice_copy(&words);
            let base_tok = crate::nested_input::ExpansionTokens { stream: sealed, text: rendered_text, places: placed_home, words: words_home };
            match moved_copies.as_deref() {
                Some(copies) => base_tok.moved(text, copies, par_bump),
                None => base_tok,
            }
        })
    };
    let fragment = Fragment {
        synthetic_blocks: &synthetic_blocks,
        tokens: FragmentTokens::LazyDeferBody(&get_tokens),
        module: src.module,
        owner: call,
        text,
        outline: &made.outline,
        items: None,
        at: Where::Expansion(src.loc),
        depth: src.depth.saturating_add(1),
        made: false,
        members_of: src.owner,
        written: src.written,
        kept: None,
        marks: column.map(|col| crate::crate_roots::TextMarks { text, column: col }),
    };
    let mut out = crate::task::lower_in_out(
        LowerCx {
            krate: base.key,
            tools: base.tools,
            edition,
            cfg: base.cfg,
            walked: base.tree,
            procs: base.procs,
            entry: false,
            harness: base.harness_module == Some(src.module),
            order: base.attr_order,
        },
        fragment,
        par_alloc,
        alloc,
        par_bump,
    );
    let mods = core::mem::replace(&mut out.mods_made, GuardedVec::new_in(par_alloc));
    let bodies = core::mem::replace(&mut out.bodies, GuardedVec::new_in(par_alloc));
    // A nested call already forced the cache. File modules and nonempty inline
    // modules can add consumers after scratch is gone. Otherwise only a whole,
    // writing body needs tokens. Keep the candidates for the conflict check.
    let tokens = if let Some(&tokens) = cached_tokens.get() {
        Some(tokens)
    } else if mods.iter().any(|m| !m.inline || m.item.at() + 1 < made.outline.item(m.item).end.at())
        || bodies.iter().any(|body| body_writes(body.text, alloc))
    {
        Some(get_tokens())
    } else {
        None
    };
    let decls = core::mem::replace(&mut out.decls, guard(DeclsBuilder::new(), par_alloc));
    ParCallResult::Ready {
        kept: pending.get(),
        src,
        decls,
        made,
        column,
        out,
        mods,
        bodies,
        tokens,
        synthetic_blocks,
        notes,
        eager_checked: eager_checked_cell.into_inner(),
    }
}

// ---------------------------------------------------------------------------------------------
// Expansion.

/// The outside of an expansion: the crate's cfg, environment, source reads and proc macros.
struct Host<'r, 'a, S> {
    library_keys: &'r [Option<CrateItemKey>; 4],
    cfg: &'r Cfg<'a, 'a>,
    blaze_edition: Option<edition::BlazeEdition>,
    file: ExpansionFile<'a>,
    /// Capture the exact token source, never an eager string or a virtual script output.
    included: Option<&'r core::cell::Cell<Option<crate::included::TokenSource<'a>>>>,
    /// The calling crate's index.
    krate: usize,
    package: &'a str,
    shown: core::cell::OnceCell<Option<GuardedString<'a>>>,
    /// The called macro's path as written at the call (`macros::sol`, `Abi`) and the call's
    /// shape: what a D111 finding of a proc macro's read names
    /// ([`LeftPackage::call`](crate::include_place::LeftPackage::call)).
    call_name: &'a str,
    call_shape: CallShape,
    /// The calling module's path (`krate::a::b`): what `module_path!()` answers; `None` for a
    /// module with no place (refused by name).
    module_path: Option<&'r str>,
    /// Whether the call is written in a body: its module is a block's or under one
    /// ([`ModuleOrigin::AnonBlock`] on its chain). An `include!` there reads its file
    /// as DATA ([`ExpandCx::include`] below).
    in_body: bool,
    sources: &'r S,
    bump: Bump<'a>,
}

const REFUSED: HostError = HostError { ask: HostAsk::ProcMacro, why: HostWhy::Refused };

impl<'a, S: SourceTexts<'a>> ExpandCx for Host<'_, 'a, S> {
    fn allows_library_macros(&self, krate: CrateItemKey) -> bool {
        self.library_keys.contains(&Some(krate))
    }

    /// The crate's environment ([`SourceTexts::crate_env`]), the one a body of the crate reads
    /// too; a source without one, or a variable cargo sets whose value is not known, is refused
    /// (rule 3), never answered unset.
    fn env(&self, name: &str) -> Result<Option<&str>, HostError> {
        host_env(self.sources.crate_env(self.krate), self.cfg, name)
    }

    fn cfg(&self, predicate: &TokenStream<'_>) -> Result<bool, HostError> {
        host_cfg(self.cfg, predicate, self.bump.alloc())
    }

    fn cfg_version_enabled(&self) -> bool {
        self.cfg.cfg_version_enabled()
    }

    fn blaze_edition(&self) -> Option<edition::BlazeEdition> {
        self.blaze_edition
    }

    /// The Reference ("Macros", built-in `include!`; core's `include_str!`): "The file is
    /// located relative to the current file (similarly to how modules are found)": the calling
    /// file's folder joined with the written path. [`crate::include_place::include_place`]
    /// applies the crate's package, repository or workspace rules at every nesting level.
    ///
    /// The kind and the place decide the read: an item-position `include!`'s file outside any
    /// body is a module file ([`SourceTexts::read`]: its items join the crate, its surface is
    /// what the names read); `include_str!`'s and `include_bytes!`'s are data
    /// ([`SourceTexts::read_data`], named with the calling file): a read of the bytes, never a
    /// module (tempo's `crates/node/tests/assets/test-genesis.json`, 2026-11-16: read as a
    /// module, it stopped the check). An `include!` in a body ([`Host::in_body`]) is data too:
    /// in expression position its file is parsed as ONE expression (the Reference, "Macros",
    /// core `include!`: "the included file is parsed as an expression"), so what its block
    /// declares is a property of the file's whole text, no module surface; the calling file's
    /// outline lists it as a data part as it lists `include_str!`'s (blaze-cli
    /// data_include.rs), and the body's lowering reads it so too (blaze-ladder body_host.rs).
    /// Successful reads outside the package are reported at the calling file.
    fn include(&self, written: &str, how: IncludeAs) -> Result<Included<'_>, HostError> {
        // The one place the path is made: the modules the file writes are found from it too.
        let seen = self.sources.crate_env(self.krate).map(|env| env.seen());
        let Some(place) = crate::include_place::include_place(self.package, seen, self.file.path, written, self.bump.alloc()) else {
            return Ok(Included::Outside);
        };
        let path = place.path;
        let found = match how {
            IncludeAs::Tokens if !self.in_body => self.sources.read(self.krate, &path).map(str::as_bytes),
            IncludeAs::Tokens | IncludeAs::Str | IncludeAs::Bytes => self.sources.read_data(self.krate, self.file.path, &path),
        };
        if let (IncludeAs::Tokens, Some(bytes), Some(slot)) = (how, found, self.included) {
            slot.set(Some(crate::included::TokenSource {
                written: keep(written, self.bump),
                path: keep(&path, self.bump),
                bytes,
            }));
        }
        if place.outside_package && found.is_some() {
            let call = match how {
                IncludeAs::Tokens => "include",
                IncludeAs::Str => "include_str",
                IncludeAs::Bytes => "include_bytes",
            };
            self.sources.left_package(self.krate, crate::include_place::LeftPackage { from: self.file.path, at: self.file.at, call, shape: CallShape::FnLike, path: &path });
        }
        Ok(found.map_or(Included::Missing, Included::Bytes))
    }

    /// Asked only from eager input (`concat!(file!(), ..)`: a plain call is a hole). One answer
    /// with the body host (front2 body_host.rs), D96 (5): `file!()` is the crate's shown path
    /// ([`CrateEnv::shown_file`](crate::crate_env::CrateEnv::shown_file)); `module_path!()` the
    /// calling module's path, as the body host gives it. core `macros/mod.rs`, `line!`: "the
    /// returned line is not necessarily the line of the line! invocation itself, but rather the
    /// first macro invocation leading up to the expansion"; `column!`: the same, "1-based ...
    /// counted in UTF-8 characters" from the line's start: so both are the call this host was
    /// made for (the topmost one), counted in its file's text. The answer is a read of the
    /// expansion, asked again before a kept one is reused (`Reads::hold`): the record holds
    /// no position, only what the call read. A refusal is the call's error, named.
    fn place(&self, what: PlaceOf) -> Result<HostPlace<'_>, HostError> {
        self.file.place(what, self.module_path, self.sources.crate_env(self.krate), &self.shown, self.bump)
    }

    /// The sources' runner, then decision D111 for a member's macro: each file its run read
    /// (a `file:<path from the served tree>` read, blaze-proc-macro sandbox.rs) outside the
    /// member's own dir ([`SeenRoot::left_package`]) is told to the sources
    /// ([`SourceTexts::left_package`]) as a finding at this call, named by the macro as
    /// written, the file by its path in the reader's space ([`served_tree`] joined with it,
    /// the form an include's finding has; the tree-relative path itself when the texts and the
    /// environment disagree on the member's folder). Derived from the read list, which a kept
    /// answer carries too (blaze-proc-macro's table, hook.rs `run`), so a kept answer gives the
    /// finding its run gave, byte for byte. A crate with no environment, or a dependency, has
    /// no such read: its sandbox serves its package alone and refuses a path leaving it by name.
    ///
    /// [`SeenRoot::left_package`]: blaze_expand::seen::SeenRoot::left_package
    /// [`served_tree`]: crate::include_place::served_tree
    fn run_proc_macro<'b>(&self, def: &MacroDefinition<'_>, call: ProcCall<'_>, alloc: Alloc<'b>) -> Result<Produced<'b>, HostError> {
        let produced = self.sources.run_proc_macro(self.krate, def, call, alloc)?;
        // D111 through the one filing every host uses (left_reads.rs; the body host's too).
        let at = crate::left_reads::CallAt { from: self.file.path, at: self.file.at, call: self.call_name, shape: self.call_shape };
        crate::left_reads::file_left_reads(self.sources, self.krate, at, &produced.reads, 0..produced.reads.list().len(), self.bump.alloc());
        Ok(produced)
    }
}

/// Last emitted token category in [`TokenRecorder`], tracked from what was actually written
/// into the rendered text so cross-token glue hazards (`//`, `/*`, `##`, `#"`, `123.`, `b'a'`,
/// `r#`, `'a'`) are detected without re-lexing.
#[derive(Clone, Copy, PartialEq, Eq)]
enum LastToken {
    Ident,
    Lifetime,
    NumLit,
    QuotedLit,
    Punct(char, Spacing),
    Delim,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum StrFlavor {
    Str,
    ByteStr,
    CStr,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CharFlavor {
    Char,
    Byte,
}

/// Rust's `Symbol::can_be_raw` (matching `crates/parser/src/lexed_str.rs`): not empty, not `_`,
/// and not a path segment keyword.
#[inline]
fn can_be_raw_ident(name: &str) -> bool {
    !matches!(name, "" | "_" | "crate" | "self" | "Self" | "super")
}

/// ASCII identifier fast-path: guaranteed to lex as a single identifier/keyword token with zero
/// lexer errors (`LexedStr`). Non-ASCII identifiers fall through `needs_lex` so Unicode
/// `XID_Start`/`XID_Continue` validation matches `rustc_lexer` exactly.
#[inline]
fn is_valid_ascii_ident(s: &str) -> bool {
    let mut bytes = s.bytes();
    bytes.next().map_or(false, |b| b.is_ascii_alphabetic() || b == b'_')
        && bytes.all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

/// Whether `s` (without any leading `-`) lexes cleanly as ONE `INT_NUMBER` with zero lexer errors.
fn is_clean_int_lit(s: &str) -> bool {
    let bytes = s.as_bytes();
    let Some(&first) = bytes.first() else {
        return false;
    };
    if !first.is_ascii_digit() {
        return false;
    }
    let mut i = 1;
    if first == b'0' {
        match bytes.get(1).copied() {
            Some(base @ (b'b' | b'o' | b'x')) => {
                i = 2;
                let mut any = false;
                while let Some(&b) = bytes.get(i) {
                    match b {
                        b'_' => {}
                        b'0'..=b'9' => any = true,
                        b'a'..=b'f' | b'A'..=b'F' if base == b'x' => any = true,
                        _ => break,
                    }
                    i += 1;
                }
                if !any {
                    return false;
                }
            }
            Some(b'0'..=b'9' | b'_') => {
                while let Some(&b) = bytes.get(i) {
                    if b.is_ascii_digit() || b == b'_' {
                        i += 1;
                    } else {
                        break;
                    }
                }
            }
            Some(_) | None => {}
        }
    } else {
        while let Some(&b) = bytes.get(i) {
            if b.is_ascii_digit() || b == b'_' {
                i += 1;
            } else {
                break;
            }
        }
    }
    match bytes.get(i).copied() {
        None => true,
        Some(b'.' | b'e' | b'E') => false,
        Some(b) if b.is_ascii_alphabetic() || b == b'_' => bytes
            .get(i + 1..)
            .map_or(false, |rest| rest.iter().all(|&c| c.is_ascii_alphanumeric() || c == b'_')),
        Some(_) => false,
    }
}

/// Whether `s` (without any leading `-`) lexes cleanly as ONE `FLOAT_NUMBER` with zero lexer errors.
fn is_clean_float_lit(s: &str) -> bool {
    let bytes = s.as_bytes();
    let Some(&first) = bytes.first() else {
        return false;
    };
    if !first.is_ascii_digit() {
        return false;
    }
    if first == b'0' && matches!(bytes.get(1), Some(b'b' | b'o' | b'x')) {
        return false;
    }
    let mut i = 1;
    while let Some(&b) = bytes.get(i) {
        if b.is_ascii_digit() || b == b'_' {
            i += 1;
        } else {
            break;
        }
    }
    let mut has_float_part = false;
    if bytes.get(i) == Some(&b'.') {
        match bytes.get(i + 1).copied() {
            None => return true,
            Some(b) if b.is_ascii_digit() => {
                has_float_part = true;
                i += 1;
                while let Some(&c) = bytes.get(i) {
                    if c.is_ascii_digit() || c == b'_' {
                        i += 1;
                    } else {
                        break;
                    }
                }
            }
            Some(_) => return false,
        }
    }
    if matches!(bytes.get(i), Some(b'e' | b'E')) {
        has_float_part = true;
        i += 1;
        if matches!(bytes.get(i), Some(b'+' | b'-')) {
            i += 1;
        }
        let mut any = false;
        while let Some(&b) = bytes.get(i) {
            if b.is_ascii_digit() {
                any = true;
                i += 1;
            } else if b == b'_' {
                i += 1;
            } else {
                break;
            }
        }
        if !any {
            return false;
        }
    }
    if !has_float_part {
        return false;
    }
    match bytes.get(i).copied() {
        None => true,
        Some(b) if b.is_ascii_alphabetic() || b == b'_' => bytes
            .get(i + 1..)
            .map_or(false, |rest| rest.iter().all(|&c| c.is_ascii_alphanumeric() || c == b'_')),
        Some(_) => false,
    }
}

/// Whether `body` inside `"..."` lexes cleanly as a single string literal with zero lexer errors.
fn is_clean_escaped_str(body: &str, flavor: StrFlavor) -> bool {
    let bytes = body.as_bytes();
    let mut i = 0;
    while let Some(&b) = bytes.get(i) {
        if flavor == StrFlavor::ByteStr && b >= 0x80 {
            return false;
        }
        if flavor == StrFlavor::CStr && b == 0 {
            return false;
        }
        match b {
            b'"' => return false,
            b'\r' => {
                if bytes.get(i + 1) != Some(&b'\n') {
                    return false;
                }
                i += 2;
            }
            b'\\' => match bytes.get(i + 1).copied() {
                Some(b'n' | b'r' | b't' | b'\\' | b'\'' | b'"') => i += 2,
                Some(b'0') => {
                    if flavor == StrFlavor::CStr {
                        return false;
                    }
                    i += 2;
                }
                Some(b'\n') => i += 2,
                Some(b'\r') if bytes.get(i + 2) == Some(&b'\n') => i += 3,
                Some(b'x') => {
                    let (Some(&h1), Some(&h2)) = (bytes.get(i + 2), bytes.get(i + 3)) else {
                        return false;
                    };
                    if !h1.is_ascii_hexdigit() || !h2.is_ascii_hexdigit() {
                        return false;
                    }
                    if flavor == StrFlavor::Str && h1 > b'7' {
                        return false;
                    }
                    if flavor == StrFlavor::CStr && h1 == b'0' && h2 == b'0' {
                        return false;
                    }
                    i += 4;
                }
                Some(_) | None => return false,
            },
            _ => i += 1,
        }
    }
    true
}

/// Whether `body` inside `r#..."..."#...` lexes cleanly as a single raw string with zero lexer errors.
fn is_clean_raw_str(body: &str, hashes: u8, flavor: StrFlavor) -> bool {
    let bytes = body.as_bytes();
    let n = usize::from(hashes);
    let mut i = 0;
    while let Some(&b) = bytes.get(i) {
        if flavor == StrFlavor::ByteStr && b >= 0x80 {
            return false;
        }
        if flavor == StrFlavor::CStr && b == 0 {
            return false;
        }
        if b == b'\r' && bytes.get(i + 1) != Some(&b'\n') {
            return false;
        }
        if b == b'"'
            && bytes
                .get(i + 1..i + 1 + n)
                .map_or(false, |tail| tail.iter().all(|&c| c == b'#'))
        {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether `body` inside `'...'` or `b'...'` lexes cleanly with zero lexer errors.
fn is_clean_char_lit(body: &str, flavor: CharFlavor) -> bool {
    match body.as_bytes() {
        [] => false,
        [b'\\', b'n' | b'r' | b't' | b'\\' | b'0' | b'\'' | b'"'] => true,
        [b'\\', b'x', h1, h2] => {
            h1.is_ascii_hexdigit()
                && h2.is_ascii_hexdigit()
                && (flavor == CharFlavor::Byte || *h1 <= b'7')
        }
        [b'\\', ..] => false,
        [b] if flavor == CharFlavor::Byte => {
            *b < 0x80 && !matches!(b, b'\'' | b'\\' | b'\n' | b'\r' | b'\t')
        }
        _ if flavor == CharFlavor::Byte => false,
        _ => {
            let mut chars = body.chars();
            chars.next().map_or(false, |c| !matches!(c, '\'' | '\\' | '\n' | '\r' | '\t'))
                && chars.next().is_none()
        }
    }
}

/// Records [`TokenColumns`] in lockstep with [`render_with`] so macro expansions are outlined via
/// [`outline_expansion`] without re-lexing (`LexedStr::new`), changing expansion outlining from
/// O(N) re-lex + O(N) parse to O(N) direct parse over recorded columns.
///
/// When the token stream contains a glued boundary or token form whose rendered text lexes
/// differently from the individual tokens (comments `//`/`/*`, `LitKind::Err`, orphan `'`,
/// pre-2021 raw lifetimes or C-strings, invalid raw idents, guarded `#"`/`##`, etc.), `needs_lex`
/// is set and [`TokenRecorder::finish`] returns `None` so the caller explicitly runs [`outline`].
pub(crate) struct TokenRecorder<'a> {
    cols: TokenColumns<'a>,
    edition: Edition,
    pending_quote: Option<u32>,
    last: Option<LastToken>,
    needs_lex: bool,
}

impl<'a> TokenRecorder<'a> {
    pub(crate) fn with_capacity_in(cap: usize, edition: Edition, alloc: Alloc<'a>) -> Self {
        Self {
            cols: TokenColumns::with_capacity_in(cap, alloc),
            edition,
            pending_quote: None,
            last: None,
            needs_lex: false,
        }
    }

    /// Finalizes recording for `rendered`: returns `Some(cols)` when the recorded tokens are
    /// guaranteed lexer-equivalent to `LexedStr::new(edition, rendered)`, or `None` when
    /// `rendered` must be lexed by [`outline`].
    pub(crate) fn finish(self, rendered: &str) -> Option<TokenColumns<'a>> {
        if self.needs_lex || self.pending_quote.is_some() {
            return None;
        }
        if u32::try_from(rendered.len()).is_err() {
            return None;
        }
        // Leading shebang (`#!` not followed by `[`) or frontmatter (`---`) changes lexing at byte 0.
        if rendered.strip_prefix("#!").map_or(false, |rest| !rest.trim_start_matches(|c: char| c.is_ascii_whitespace()).starts_with('['))
            || rendered.starts_with("---")
        {
            return None;
        }
        Some(self.cols)
    }

    #[inline]
    fn at_least_2021(&self) -> bool {
        matches!(self.edition, Edition::E2021 | Edition::E2024)
    }

    #[inline]
    fn offsets(&mut self, start: usize, end: usize) -> Option<(u32, u32)> {
        match (u32::try_from(start), u32::try_from(end)) {
            (Ok(s), Ok(e)) => Some((s, e)),
            (Err(_), _) | (_, Err(_)) => {
                self.needs_lex = true;
                None
            }
        }
    }

    #[inline]
    fn check_space(&mut self, spaced: bool) {
        if spaced && self.pending_quote.is_some() {
            self.pending_quote = None;
            self.needs_lex = true;
        }
    }

    #[inline]
    fn last_glues_ident_start(&self) -> bool {
        matches!(
            self.last,
            Some(
                LastToken::Ident
                    | LastToken::Lifetime
                    | LastToken::NumLit
                    | LastToken::QuotedLit
                    | LastToken::Punct('_', _)
            )
        )
    }

    fn record_dollar_crate(&mut self, spaced: bool, in_def: bool, start: usize, end: usize) {
        if self.needs_lex {
            return;
        }
        self.check_space(spaced);
        if self.pending_quote.is_some() {
            self.pending_quote = None;
            self.needs_lex = true;
            return;
        }
        if !spaced && !in_def && self.last_glues_ident_start() {
            self.needs_lex = true;
            return;
        }
        let Some((s, e)) = self.offsets(start, end) else { return };
        if self.cols.push_dollar_crate(in_def, self.edition, s, e).is_err() {
            self.needs_lex = true;
            return;
        }
        self.last = Some(LastToken::Ident);
    }

    fn record_ident(&mut self, spaced: bool, text: &str, raw: Raw, start: usize, end: usize) {
        if self.needs_lex {
            return;
        }
        self.check_space(spaced);
        let Some((s, e)) = self.offsets(start, end) else { return };
        if let Some(q) = self.pending_quote.take() {
            let valid = match raw {
                Raw::Yes => self.at_least_2021() && can_be_raw_ident(text) && is_valid_ascii_ident(text),
                Raw::No => {
                    if let Some(raw_name) = text.strip_prefix("r#") {
                        self.at_least_2021() && can_be_raw_ident(raw_name) && is_valid_ascii_ident(raw_name)
                    } else {
                        is_valid_ascii_ident(text)
                    }
                }
            };
            if !valid || self.cols.push_lifetime(self.edition, q, e).is_err() {
                self.needs_lex = true;
                return;
            }
            self.last = Some(LastToken::Lifetime);
            return;
        }
        if !spaced && self.last_glues_ident_start() {
            self.needs_lex = true;
            return;
        }
        if let Some(body) = text.strip_prefix('\'').filter(|_| raw == Raw::No) {
            let valid = if let Some(raw_name) = body.strip_prefix("r#") {
                self.at_least_2021() && can_be_raw_ident(raw_name) && is_valid_ascii_ident(raw_name)
            } else {
                is_valid_ascii_ident(body)
            };
            if !valid || self.cols.push_lifetime(self.edition, s, e).is_err() {
                self.needs_lex = true;
                return;
            }
            self.last = Some(LastToken::Lifetime);
            return;
        }
        let valid = match raw {
            Raw::Yes => can_be_raw_ident(text) && is_valid_ascii_ident(text),
            Raw::No => is_valid_ascii_ident(text),
        };
        if !valid || self.cols.push_ident(text, raw == Raw::Yes, self.edition, s, e).is_err() {
            self.needs_lex = true;
            return;
        }
        self.last = Some(LastToken::Ident);
    }

    fn record_punct(&mut self, spaced: bool, ch: char, spacing: Spacing, start: usize, end: usize) {
        if self.needs_lex {
            return;
        }
        self.check_space(spaced);
        if ch == '\'' {
            if self.pending_quote.is_some() || (!spaced && self.last_glues_ident_start()) {
                self.pending_quote = None;
                self.needs_lex = true;
                return;
            }
            let Some((s, _)) = self.offsets(start, end) else { return };
            self.pending_quote = Some(s);
            return;
        }
        if self.pending_quote.is_some() {
            self.pending_quote = None;
            self.needs_lex = true;
            return;
        }
        if !spaced {
            let hazard = match (self.last, ch) {
                (Some(LastToken::Punct('/', _)), '/' | '*') => true,
                (Some(LastToken::Punct('#', _)), '#') => true,
                (Some(LastToken::NumLit), '.') => true,
                (_, '#' | '_') if self.last_glues_ident_start() => true,
                (Some(LastToken::Ident | LastToken::Lifetime | LastToken::NumLit | LastToken::QuotedLit
                    | LastToken::Punct(..) | LastToken::Delim) | None, _) => false,
            };
            if hazard {
                self.needs_lex = true;
                return;
            }
        }
        let Some((s, e)) = self.offsets(start, end) else { return };
        match self.cols.push_punct(ch, self.edition, s, e) {
            Ok(true) => self.last = Some(LastToken::Punct(ch, spacing)),
            Ok(false) | Err(_) => self.needs_lex = true,
        }
    }

    fn record_delim(&mut self, spaced: bool, delim: DelimToken, open: bool, start: usize, end: usize) {
        if self.needs_lex {
            return;
        }
        self.check_space(spaced);
        if self.pending_quote.is_some() {
            self.pending_quote = None;
            self.needs_lex = true;
            return;
        }
        let Some((s, e)) = self.offsets(start, end) else { return };
        if self.cols.push_delim(delim, open, self.edition, s, e).is_err() {
            self.needs_lex = true;
            return;
        }
        self.last = Some(LastToken::Delim);
    }

    fn record_lit(&mut self, spaced: bool, kind: LitKind, text: &str, suffix_len: u32, start: usize, end: usize) {
        if self.needs_lex {
            return;
        }
        self.check_space(spaced);
        if self.pending_quote.is_some() {
            self.pending_quote = None;
            self.needs_lex = true;
            return;
        }
        if matches!(kind, LitKind::Err) {
            self.needs_lex = true;
            return;
        }
        if matches!(kind, LitKind::CStr | LitKind::CStrRaw(_)) && !self.at_least_2021() {
            self.needs_lex = true;
            return;
        }
        if !spaced {
            let hazard = self.last_glues_ident_start()
                || matches!((self.last, kind), (Some(LastToken::Punct('#', _)), LitKind::Str))
                || matches!(
                    (self.last, kind),
                    (Some(LastToken::Punct('.', Spacing::Joint)), LitKind::Integer | LitKind::Float)
                );
            if hazard {
                self.needs_lex = true;
                return;
            }
        }
        let Some((s, e)) = self.offsets(start, end) else { return };
        match kind {
            LitKind::Integer => {
                let (neg, num) = match text.strip_prefix('-') {
                    Some(rest) => (true, rest),
                    None => (false, text),
                };
                if !is_clean_int_lit(num) {
                    self.needs_lex = true;
                    return;
                }
                if neg {
                    let minus_end = s.saturating_add(1);
                    if self.cols.push_punct('-', self.edition, s, minus_end) != Ok(true)
                        || self.cols.push_lit(LitToken::Integer, self.edition, minus_end, e).is_err()
                    {
                        self.needs_lex = true;
                        return;
                    }
                } else if self.cols.push_lit(LitToken::Integer, self.edition, s, e).is_err() {
                    self.needs_lex = true;
                    return;
                }
                self.last = Some(LastToken::NumLit);
            }
            LitKind::Float => {
                let (neg, num) = match text.strip_prefix('-') {
                    Some(rest) => (true, rest),
                    None => (false, text),
                };
                if !is_clean_float_lit(num) {
                    self.needs_lex = true;
                    return;
                }
                if neg {
                    let minus_end = s.saturating_add(1);
                    if self.cols.push_punct('-', self.edition, s, minus_end) != Ok(true)
                        || self.cols.push_lit(LitToken::Float, self.edition, minus_end, e).is_err()
                    {
                        self.needs_lex = true;
                        return;
                    }
                } else if self.cols.push_lit(LitToken::Float, self.edition, s, e).is_err() {
                    self.needs_lex = true;
                    return;
                }
                self.last = Some(LastToken::NumLit);
            }
            LitKind::Err => {
                self.needs_lex = true;
            }
            LitKind::Str
            | LitKind::ByteStr
            | LitKind::CStr
            | LitKind::Char
            | LitKind::Byte
            | LitKind::StrRaw(_)
            | LitKind::DocStrRaw(_)
            | LitKind::ByteStrRaw(_)
            | LitKind::CStrRaw(_) => {
                let Ok(suffix_len) = usize::try_from(suffix_len) else {
                    self.needs_lex = true;
                    return;
                };
                let split = text.len().saturating_sub(suffix_len);
                let (Some(body), Some(suffix)) = (text.get(..split), text.get(split..)) else {
                    self.needs_lex = true;
                    return;
                };
                if !suffix.is_empty() && !is_valid_ascii_ident(suffix) {
                    self.needs_lex = true;
                    return;
                }
                let (lit_tok, clean) = match kind {
                    LitKind::Str => (LitToken::Str, is_clean_escaped_str(body, StrFlavor::Str)),
                    LitKind::ByteStr => (LitToken::ByteStr, is_clean_escaped_str(body, StrFlavor::ByteStr)),
                    LitKind::CStr => (LitToken::CStr, is_clean_escaped_str(body, StrFlavor::CStr)),
                    LitKind::StrRaw(n) | LitKind::DocStrRaw(n) => (LitToken::Str, is_clean_raw_str(body, n, StrFlavor::Str)),
                    LitKind::ByteStrRaw(n) => (LitToken::ByteStr, is_clean_raw_str(body, n, StrFlavor::ByteStr)),
                    LitKind::CStrRaw(n) => (LitToken::CStr, is_clean_raw_str(body, n, StrFlavor::CStr)),
                    LitKind::Char => (LitToken::Char, is_clean_char_lit(body, CharFlavor::Char)),
                    LitKind::Byte => (LitToken::Byte, is_clean_char_lit(body, CharFlavor::Byte)),
                    LitKind::Integer | LitKind::Float | LitKind::Err => {
                        self.needs_lex = true;
                        return;
                    }
                };
                if !clean || self.cols.push_lit(lit_tok, self.edition, s, e).is_err() {
                    self.needs_lex = true;
                    return;
                }
                self.last = Some(LastToken::QuotedLit);
            }
        }
    }
}

/// The slab and the declaration rows come from one parse in the renderer's byte coordinates.
/// The rows are copied to the crate only after block-call classification.
fn outline_expansion<'a>(
    expansion: &blaze_expand::Expansion<'_>,
    text: &str,
    columns: Option<&TokenColumns<'_>>,
    places: &[(u32, u32, u32)],
    edition: Edition,
    verification: blaze_zir::VerificationEnabled,
    alloc: Alloc<'a>,
) -> Result<(Guarded<'a, ZirSlab>, blaze_zir::OutlineScratch<'a>), blaze_zir::ParseError> {
    let mut scratch = blaze_zir::OutlineScratch::new_in(alloc);
    let slab = with alloc = alloc {
        ZirSlab::from_expansion(
            expansion, blaze_zir::parser_edition(edition), blaze_zir::Extensions::NONE, verification,
            RenderedItems { text, columns, places, scratch: &mut scratch },
        )
    }?;
    Ok((guard(slab, alloc), scratch))
}

fn expansion_outline_note<'a>(macro_name: &'a str, error: blaze_zir::ParseError, bump: Bump<'a>) -> ExpandNote<'a> {
    let mut message = GuardedString::new_in(bump.alloc());
    push_fmt(&mut message, format_args!("{error:?}"));
    ExpandNote::NotItems { macro_name, message: keep(&message, bump) }
}

/// A token stream as source text: a space between tokens unless the first is glued to the
/// next ([`blaze_expand::glued_in_text`]: joint, except an unsuffixed integer before a `.`,
/// which would lex back as a float); a `$crate` at token `at` is written `$crate` when it sits
/// inside a macro definition the expansion writes (`macro_rules! m { .. }`, `macro m { .. }`),
/// else `crate`, placed with the crate `dollar(at)` names; invisible groups dropped.
///
/// The Reference, "Macros By Example", "Hygiene": `$crate` names the crate that defines the
/// macro wherever the macro is called, so a definition keeps it: alloy-primitives'
/// `fixed_bytes_macros!` writes `address!`, whose body calls `$crate::hex!`; written as
/// `crate::hex!` a call from another crate would name the caller's `hex`.
///
/// token-mark-2 & token-mark-3 (drive.md "A token keeps its mark"): no spelled token. Outside a
/// definition a `$crate` is written as `crate` and placed with its crate (`placed`'s fourth
/// value), whose row carries [`crate::crate_roots::root_mark`]; inside one it is written `$crate`
/// and also placed with its crate so lowering records a uniform foreign `dollar_crate` on
/// `MacroSrc`, while a single definition mixing `$crate` from two different crates is refused
/// ([`crate::crate_roots::ForeignDollarCrate`]).
///
/// `#[macro_export(local_inner_macros)]` is carried as token hygiene on each token's mark
/// (`TextMark::local_inner`), never by rewriting tokens into `$crate::` here, so nested macro
/// arguments and `stringify!` keep their exact tokens while single-segment bare function-like
/// macro calls resolve in the defining crate.
pub(crate) fn render_with<'a, W: Extend<Option<u32>>>(
    stream: &TokenStream<'_>,
    here: Option<CrateItemKey>,
    dollar: impl Fn(usize) -> Option<CrateItemKey>,
    // Told each written token's index and its bytes in the text (a `$crate` pair: the `$`'s
    // index): the origin column's places.
    placed: &mut dyn FnMut(usize, usize, usize, Option<CrateItemKey>),
    // With `Some`, one entry pushed per stream token, in order: the index of the token's first
    // word in the text as a lexer reads it back (`None`: an invisible delimiter, which writes
    // none). The one place that knows how many words each token is written as
    // ([`crate::nested_input::InputTokens::written`]: a nested call's input indexes as written).
    mut words: Option<&mut W>,
    // With `Some`, records lexer-equivalent `TokenColumns` in lockstep so the expansion is
    // outlined via `outline_expansion` without re-lexing (`LexedStr::new`).
    mut token_rec: Option<&mut TokenRecorder<'_>>,
    alloc: Alloc<'a>,
) -> Result<GuardedString<'a>, crate::crate_roots::ForeignDollarCrate> {
    let tokens = stream.tokens();
    let mut out = GuardedString::new_in(alloc);
    let mut prev: Option<TokenKind> = None;
    let mut at = 0;
    // The words written so far: `$crate` as `crate` is one, as `$crate` two (`$`, `crate`).
    // A single stream token can write two words. Only positions representable
    // by the nested input map get an index, the others remain unplaced.
    let mut word = 0usize;
    fn note_word<W: Extend<Option<u32>>>(words: &mut Option<&mut W>, at: Option<u32>) {
        if let Some(words) = words {
            words.extend(core::iter::once(at));
        }
    }
    // Groups open now; the depth a definition's body opened at while inside one; how far the
    // tokens read so far are into `macro_rules ! name` (1, 2, 3) or `macro name` (4, 5).
    let mut depth = 0usize;
    let mut in_def: Option<usize> = None;
    let mut def_head = 0u8;
    // True while inside a 2.0 `macro name(...) { ... }` parameter list so the immediately
    // following `{ ... }` body continues the same definition.
    let mut macro2_params = false;
    // Uniform `$crate` crate seen so far inside the current `in_def` definition: if two `$crate`
    // tokens in the same definition name distinct crates, refuse (`ForeignDollarCrate`).
    let mut def_crate_seen: Option<CrateItemKey> = None;
    // A `$crate` no expansion wrote (tokio's `doc! { macro_rules! try_join { .. $crate .. } }`:
    // in the call's own tokens) names the crate whose text holds it, the one expanding.
    // Returns the crate a written `crate` / `$crate` stands for (its row's root), `None` for none.
    let crate_of = |out: &mut GuardedString<'_>, krate: Option<CrateItemKey>, in_def: bool, seen: &mut Option<CrateItemKey>| -> Result<Option<CrateItemKey>, crate::crate_roots::ForeignDollarCrate> {
        if in_def {
            out.push_str("$crate");
            if let Some(eff) = krate.or(here) {
                match *seen {
                    None => *seen = Some(eff),
                    Some(prev) if prev != eff => {
                        let foreign = if here == Some(eff) { prev } else { eff };
                        return Err(crate::crate_roots::ForeignDollarCrate { krate: foreign });
                    }
                    Some(_) => {}
                }
            }
            return Ok(krate);
        }
        out.push_str("crate");
        Ok(krate)
    };
    /// A literal's body between `quote`s, `start` and `hashes` before, `suffix` after.
    fn quoted(out: &mut GuardedString<'_>, start: &str, hashes: u8, quote: char, body: &str, suffix: &str) {
        out.push_str(start);
        for _ in 0..hashes {
            out.push('#');
        }
        out.push(quote);
        out.push_str(body);
        out.push(quote);
        for _ in 0..hashes {
            out.push('#');
        }
        out.push_str(suffix);
    }
    /// Whether `tokens[at..]` is a desugared doc comment (`# [ doc = DocStrRaw ]` or
    /// `# ! [ doc = DocStrRaw ]`): returns `(inner, token_count, body)`.
    fn doc_comment_at<'s>(stream: &'s TokenStream<'_>, at: usize) -> Option<(bool, usize, &'s str)> {
        let tokens = stream.tokens();
        if !matches!(tokens.get(at).map(|t| t.kind), Some(TokenKind::Punct { char: '#', .. })) {
            return None;
        }
        let inner = matches!(tokens.get(at + 1).map(|t| t.kind), Some(TokenKind::Punct { char: '!', .. }));
        let open = at + 1 + usize::from(inner);
        if tokens.get(open).map(|t| t.kind) != Some(TokenKind::Open(Delim::Bracket)) {
            return None;
        }
        let doc = tokens.get(open + 1)?;
        if !matches!(doc.kind, TokenKind::Ident { raw: Raw::No, .. }) || stream.text_of(doc) != "doc" {
            return None;
        }
        if !matches!(tokens.get(open + 2).map(|t| t.kind), Some(TokenKind::Punct { char: '=', .. })) {
            return None;
        }
        let lit = tokens.get(open + 3)?;
        if !matches!(lit.kind, TokenKind::Literal { kind: LitKind::DocStrRaw(_), suffix_len: 0, .. }) {
            return None;
        }
        if tokens.get(open + 4).map(|t| t.kind) != Some(TokenKind::Close(Delim::Bracket)) {
            return None;
        }
        Some((inner, open + 5 - at, stream.text_of(lit)))
    }
    /// Whether `body` can be written directly inside `/**body*/` (or `/*!body*/` when `inner`).
    fn valid_block_doc_body(body: &str, inner: bool) -> bool {
        if body.is_empty() || body.contains('\r') {
            return false;
        }
        if !inner && (body.starts_with('*') || body.starts_with('/')) {
            return false;
        }
        let bytes = body.as_bytes();
        let mut i = 0usize;
        let mut nesting = 0usize;
        while let Some(&b) = bytes.get(i) {
            if b == b'/' && bytes.get(i + 1) == Some(&b'*') {
                nesting += 1;
                i += 2;
            } else if b == b'*' && bytes.get(i + 1) == Some(&b'/') {
                let Some(next) = nesting.checked_sub(1) else {
                    return false;
                };
                nesting = next;
                i += 2;
            } else {
                i += 1;
            }
        }
        nesting == 0
    }
    while let Some(token) = tokens.get(at) {
        let text = stream.text_of(token);
        if matches!(token.kind, TokenKind::Open(Delim::Invisible) | TokenKind::Close(Delim::Invisible)) {
            note_word(&mut words, None);
            at += 1;
            continue;
        }
        // Inside a generated `macro_rules!` / `macro` definition, render desugared doc comments
        // back as doc-comment syntax (`///...\n` / `/**...*/`) so re-lexing `MacroBody::Rules`
        // preserves `LitKind::DocStrRaw` provenance (so `Compiler::doc_attr_end` still ignores doc
        // comments in generated matchers while keeping explicit `#[doc = r"..."]`).
        if let Some((inner, len, body)) = in_def.and_then(|_| doc_comment_at(stream, at)) {
            let as_line = !body.contains('\n') && !body.contains('\r') && (inner || !body.starts_with('/'));
            let as_block = !as_line && valid_block_doc_body(body, inner);
            if as_line || as_block {
                if let Some(rec) = token_rec.as_deref_mut() {
                    rec.needs_lex = true;
                }
                if !out.is_empty() && !out.ends_with('\n') {
                    out.push(' ');
                }
                let start = out.len();
                if as_line {
                    out.push_str(if inner { "//!" } else { "///" });
                    out.push_str(body);
                    let comment_end = out.len();
                    out.push('\n');
                    placed(at, start, comment_end, None);
                    prev = None;
                } else {
                    out.push_str(if inner { "/*!" } else { "/**" });
                    out.push_str(body);
                    out.push_str("*/");
                    placed(at, start, out.len(), None);
                    prev = Some(TokenKind::Close(Delim::Bracket));
                }
                for k in 0..len {
                    note_word(&mut words, u32::try_from(word + k).ok());
                }
                word += len;
                at += len;
                continue;
            }
        }
        let spaced = prev.map_or(false, |p| !blaze_expand::glued_in_text(p, token.kind));
        if spaced {
            out.push(' ');
        }
        let (first, start) = (at, out.len());
        // The written `crate`'s crate.
        let mut root: Option<CrateItemKey> = None;
        let named_def = def_head;
        def_head = match (def_head, token.kind) {
            (_, TokenKind::Ident { raw: Raw::No, .. }) if text == "macro_rules" => 1,
            (_, TokenKind::Ident { raw: Raw::No, .. }) if text == "macro" => 4,
            (1, TokenKind::Punct { char: '!', .. }) => 2,
            (2, TokenKind::Ident { .. }) => 3,
            (4, TokenKind::Ident { .. }) => 5,
            (_, TokenKind::Ident { .. } | TokenKind::Punct { .. } | TokenKind::Literal { .. }
                | TokenKind::Open(_) | TokenKind::Close(_)) => 0,
        };
        match token.kind {
            TokenKind::Open(delim @ (Delim::Paren | Delim::Brace | Delim::Bracket)) => {
                if in_def.is_none() {
                    if named_def == 3 || named_def == 5 {
                        in_def = Some(depth);
                        def_crate_seen = None;
                        macro2_params = named_def == 5 && delim == Delim::Paren;
                    } else if named_def == 6 && delim == Delim::Brace {
                        in_def = Some(depth);
                    }
                }
                depth += 1;
            }
            TokenKind::Close(Delim::Paren | Delim::Brace | Delim::Bracket) => {
                depth = depth.saturating_sub(1);
                if in_def == Some(depth) {
                    in_def = None;
                    if macro2_params {
                        macro2_params = false;
                        def_head = 6;
                    } else {
                        def_crate_seen = None;
                    }
                }
            }
            TokenKind::Open(Delim::Invisible) | TokenKind::Close(Delim::Invisible)
            | TokenKind::Ident { .. } | TokenKind::Punct { .. } | TokenKind::Literal { .. } => {}
        }
        // A `$crate` is one word written as `crate`, two as `$crate` (`$`, `crate`).
        let crate_words = if in_def.is_some() { 2 } else { 1 };
        note_word(&mut words, u32::try_from(word).ok());
        let mut own = 1;
        match token.kind {
            TokenKind::Punct { char: '$', .. } if stream.dollar_crate_len(at) == Some(2) => {
                at += 1;
                // The pair's `crate`: the same word(s) as its `$`.
                note_word(&mut words, u32::try_from(word).ok());
                own = crate_words;
                root = crate_of(&mut out, dollar(at), in_def.is_some(), &mut def_crate_seen)?;
                if let Some(rec) = token_rec.as_deref_mut() {
                    rec.record_dollar_crate(spaced, in_def.is_some(), start, out.len());
                }
            }
            TokenKind::Ident { raw: Raw::No, .. } if text == "$crate" => {
                own = crate_words;
                root = crate_of(&mut out, dollar(at), in_def.is_some(), &mut def_crate_seen)?;
                if let Some(rec) = token_rec.as_deref_mut() {
                    rec.record_dollar_crate(spaced, in_def.is_some(), start, out.len());
                }
            }
            TokenKind::Ident { raw: Raw::Yes, .. } => {
                out.push_str("r#");
                out.push_str(text);
                if let Some(rec) = token_rec.as_deref_mut() {
                    rec.record_ident(spaced, text, Raw::Yes, start, out.len());
                }
            }
            TokenKind::Ident { raw: Raw::No, .. } => {
                out.push_str(text);
                if let Some(rec) = token_rec.as_deref_mut() {
                    rec.record_ident(spaced, text, Raw::No, start, out.len());
                }
            }
            TokenKind::Punct { char, spacing } => {
                out.push(char);
                if let Some(rec) = token_rec.as_deref_mut() {
                    rec.record_punct(spaced, char, spacing, start, out.len());
                }
            }
            TokenKind::Literal { kind, suffix_len, .. } => {
                let split = text.len().checked_sub(u32_to_usize(suffix_len)).filter(|&i| text.is_char_boundary(i));
                let (body, suffix) = match split {
                    Some(i) => text.split_at(i),
                    None => {
                        // Malformed suffix metadata cannot describe a Rust suffix.
                        // Keep the complete literal and require a fresh lex.
                        if let Some(rec) = token_rec.as_deref_mut() {
                            rec.needs_lex = true;
                        }
                        (text, "")
                    }
                };
                match kind {
                    LitKind::Str => quoted(&mut out, "", 0, '"', body, suffix),
                    LitKind::StrRaw(n) | LitKind::DocStrRaw(n) if !blaze_expand::raw_str_fits(n, body) => {
                        out.push('"');
                        for ch in body.escape_debug() {
                            out.push(ch);
                        }
                        out.push('"');
                        out.push_str(suffix);
                    }
                    LitKind::StrRaw(n) | LitKind::DocStrRaw(n) => quoted(&mut out, "r", n, '"', body, suffix),
                    LitKind::ByteStr => quoted(&mut out, "b", 0, '"', body, suffix),
                    LitKind::ByteStrRaw(n) => quoted(&mut out, "br", n, '"', body, suffix),
                    LitKind::CStr => quoted(&mut out, "c", 0, '"', body, suffix),
                    LitKind::CStrRaw(n) => quoted(&mut out, "cr", n, '"', body, suffix),
                    LitKind::Char => quoted(&mut out, "", 0, '\'', body, suffix),
                    LitKind::Byte => quoted(&mut out, "b", 0, '\'', body, suffix),
                    LitKind::Integer | LitKind::Float => {
                        // A proc macro can supply a negative number as a single stream
                        // literal. Source lexing sees the minus and the number separately.
                        own = 1 + usize::from(text.starts_with('-'));
                        out.push_str(text);
                    }
                    LitKind::Err => out.push_str(text),
                }
                if let Some(rec) = token_rec.as_deref_mut() {
                    rec.record_lit(spaced, kind, text, suffix_len, start, out.len());
                }
            }
            TokenKind::Open(Delim::Paren) => {
                out.push('(');
                if let Some(rec) = token_rec.as_deref_mut() {
                    rec.record_delim(spaced, DelimToken::Paren, true, start, out.len());
                }
            }
            TokenKind::Open(Delim::Brace) => {
                out.push('{');
                if let Some(rec) = token_rec.as_deref_mut() {
                    rec.record_delim(spaced, DelimToken::Brace, true, start, out.len());
                }
            }
            TokenKind::Open(Delim::Bracket) => {
                out.push('[');
                if let Some(rec) = token_rec.as_deref_mut() {
                    rec.record_delim(spaced, DelimToken::Bracket, true, start, out.len());
                }
            }
            TokenKind::Close(Delim::Paren) => {
                out.push(')');
                if let Some(rec) = token_rec.as_deref_mut() {
                    rec.record_delim(spaced, DelimToken::Paren, false, start, out.len());
                }
            }
            TokenKind::Close(Delim::Brace) => {
                out.push('}');
                if let Some(rec) = token_rec.as_deref_mut() {
                    rec.record_delim(spaced, DelimToken::Brace, false, start, out.len());
                }
            }
            TokenKind::Close(Delim::Bracket) => {
                out.push(']');
                if let Some(rec) = token_rec.as_deref_mut() {
                    rec.record_delim(spaced, DelimToken::Bracket, false, start, out.len());
                }
            }
            TokenKind::Open(Delim::Invisible) | TokenKind::Close(Delim::Invisible) => {}
        }
        placed(first, start, out.len(), root);
        word += own;
        prev = Some(token.kind);
        at += 1;
    }
    Ok(out)
}

/// How many foreign `$crate` roots the rendered text writes, plus 1 if the expansion carries ANY
/// non-transparent `local_inner_macros` mark (including same-crate marks, so a bare `helper!()`
/// inside a submodule or block cannot lose its mark and bind an invocation-site/body-local shadow
/// instead of `$crate::helper!`). Non-zero means the origin column is indispensable: losing it
/// must refuse the expansion with `RootsLost` instead of silently proceeding with `marks: None`.
fn roots_written_for(roots: &[(u32, CrateItemKey)], expansion: &blaze_expand::Expansion<'_>, here: CrateItemKey) -> usize {
    roots.iter().filter(|(_, k)| *k != here).count()
        + usize::from(expansion.tokens.contexts().iter().any(|n| {
            n.mark.transparency != blaze_expand::Transparency::Transparent && n.mark.local_inner
        }))
}

/// Expands one call the fill asked for: its declarations and text, or `None` (noted) when it
/// adds nothing.
///
/// The call's working memory (its input, the matcher's expansion, the rendering, the origin
/// column, the kept entry's bytes) is held where `scratch` says ([`crate::task::Par::
/// call_scratch`]): in a scratch the Par resets once [`expand_call`] returns, or in the
/// crate's allocator. What outlives the call [`expand_call`] writes in the crate's allocator
/// itself (`base.alloc`), each piece at its exact size: so the frame's peak is what is kept
/// plus one call's scratch, and the two answers write equal bytes.
fn expand_decls<'a, 'p: 'a, S: SourceTexts<'a>, P: Par>(
    base: &Base<'_, 'a, S>,
    run: &Run<'a, '_, 'p>,
    call: ItemKey,
    def: Def,
    part: PartMark<'_>,
    seen: &dyn Fn(ItemKey, &str),
    scratch: CallScratch<'_>,
    refused_env: &crate::refused::EnvRefusal<'a>,
    last: &core::cell::Cell<Option<ExpandNote<'a>>>,
    parallel: Option<(&P, Bump<'a>)>,
) -> Option<(Guarded<'a, DeclsBuilder<'a, &'a str>>, Option<&'a ExpansionText<'a>>)> {
    // A single call or a serial replay can itself produce a whole body wave.
    // End the call's scratch loan before workers acquire their own scratch.
    let mut pending = None;
    let out = crate::task::Scratch::run(scratch, Arena::of(base.bump), |arena| {
        let mut discover = |bodies: &[crate::task::BodySrc<'a>], writer: Option<HeldBodyWriter<'a>>, tokens: Option<&dyn Fn() -> crate::nested_input::ExpansionTokens<'a>>| {
            if bodies.is_empty() {
                return;
            }
            if parallel.is_none() || (base.blocks == BlocksAt::Held && bodies.len() < 8) {
                blocks_of(base, run, bodies, writer, arena.alloc(), tokens, None::<(&crate::task::Serial, Bump<'a>)>);
                return;
            }
            // The deferred renderer belongs to the call. Only seal it when a
            // body can consume tokens, and never send it to another thread.
            let kept = tokens.filter(|_| bodies.iter().any(|b| body_writes(b.text, arena.alloc()))).map(render_tokens);
            pending = Some((GuardedVec::from_slice_in(bodies, base.alloc), writer, kept));
        };
        expand_call(arena, base, run, call, def, part, seen, refused_env, last, &mut discover)
    });
    if let Some((bodies, writer, kept)) = pending {
        if let Some(tokens) = kept {
            blocks_of(base, run, &bodies, writer, base.alloc, Some(&|| tokens), parallel);
        } else {
            blocks_of(base, run, &bodies, writer, base.alloc, None, parallel);
        }
    }
    out
}

type DiscoverBodies<'r, 'a> = &'r mut dyn FnMut(
    &[crate::task::BodySrc<'a>],
    Option<HeldBodyWriter<'a>>,
    Option<&dyn Fn() -> crate::nested_input::ExpansionTokens<'a>>,
);

/// [`expand_decls`]'s one call, its work in `arena` (a scratch or the crate's own bump), what
/// it keeps in `base.alloc` (`home`).
fn expand_call<'a, 'p: 'a, S: SourceTexts<'a>>(
    arena: Arena<'_>,
    base: &Base<'_, 'a, S>,
    run: &Run<'a, '_, 'p>,
    call: ItemKey,
    def: Def,
    part: PartMark<'_>,
    seen: &dyn Fn(ItemKey, &str),
    refused_env: &crate::refused::EnvRefusal<'a>,
    last: &core::cell::Cell<Option<ExpandNote<'a>>>,
    discover: DiscoverBodies<'_, 'a>,
) -> Option<(Guarded<'a, DeclsBuilder<'a, &'a str>>, Option<&'a ExpansionText<'a>>)> {
    // `home` keeps what outlives the call; `arena` is the call's work. The kept entry's bytes
    // are the one arena-lived output (`kept::write_entry`); every other callee is still
    // allocator-general and takes the downgrade (`alloc`), until it converts with the scope
    // group (CONVERT-scope.md, "expand_call").
    let alloc = arena.alloc();
    let home = base.alloc;
    let home_bump = base.bump;
    let src = base.tables.calls.get(&call).copied().or_else(|| run.tables.get_call(call));
    let Some(src) = src else {
        last.set(Some(ExpandNote::UnknownCall));
        run.note(NamesNote::Expand { call, at: None, note: ExpandNote::UnknownCall });
        return None;
    };
    // Every note of the call is kept as its last: a return of nothing follows the note that
    // says why (`FillCx::expand_call` keeps it as the refusal's reason).
    let note = |note: ExpandNote<'a>| {
        last.set(Some(note));
        run.note(NamesNote::Expand { call, at: Some(src.loc), note });
    };
    // A derived item's keep call: no macro, its expansion the item itself (attr-bang-kind-2).
    if def == crate::cells::KEEP_ITEM {
        return keep_item(base, run, call, src, part, KeepAs::Item, &note, discover);
    }
    // A proc-macro crate's harness: no macro, its expansion the `_DECLS` static (D175).
    if def == crate::cells::PROC_MACRO_HARNESS {
        return keep_item(base, run, call, src, part, KeepAs::Harness, &note, discover);
    }
    let def_key = def.key;
    let mac = run.tables.get_macro(def_key).or_else(|| base.own_macro(def_key));
    // A macro of another crate: its definition there, its `$crate` and edition that crate's.
    let (mac, def_krate, def_edition, runner) = match mac {
        Some(mac) => (Some(mac), base.key, base.edition, base.sources.proc_macro_key(base.index)),
        None => match base.built.of(def_key) {
            Some(other) => {
                let mac = other.macro_of(def_key);
                if let Some(asked) = base.built.asked {
                    asked.ask_macro(def_key, mac);
                }
                (mac, other.key(), other.edition(), other.proc_key())
            }
            None => (None, base.key, base.edition, None),
        },
    };
    let Some(mac) = mac else {
        note(ExpandNote::NoDefinition { shape: src.kind, name: src.name });
        return None;
    };
    // A function-like call a block's module holds ([`crate::blocks`]: at a statement's start or
    // in an expression, `let v = vec![1]`) is expanded here only for the items its expansion may
    // declare in that block (the Reference, "Statements", "Item declarations"). An expansion is
    // its definition's transcribed text with fragments of the call's input: when neither may
    // write an item (blaze_zir::nested::may_declare, a superset; the definition's answer
    // read once by its key, `Prepares::may_declare`), it declares nothing, and its blocks hold
    // no item or call, so no module of it is named by the body (front2 scope_table.rs gives
    // such a block no ordinal). The body's lowering expands it alone, as before it was listed.
    // A builtin writes no item but `include!`'s file and `global_asm!`; a proc macro's output
    // is not known before it runs, so a proc macro is always expanded.
    let format_args_builtin = is_format_args(mac.body);
    let in_block_module = run.made
        .get_with(shard_of_item_key(src.module), &src.module, |m| {
            m.origin.is_block()
        })
        .unwrap_or(false);
    // A block call with no declarations still needs the caller-edition refusal.
    let allow_user_macros = !blaze_expand::denies_rust_macros(base.blaze_edition);
    if src.kind == CallShape::FnLike && in_block_module
        && (allow_user_macros || matches!(mac.body, MacroBody::BuiltinFn(_)))
        && skip_block_call(run.prepares, def_key, mac.body, src.input) {
        return Some((guard(DeclsBuilder::new(), home), None));
    }
    let edition = base.edition;
    let lexed = |text: &str, what: Lexed| match lex(text, edition, alloc) {
        Ok(stream) => Some(stream),
        Err(error) => {
            note(ExpandNote::Lex { macro_name: mac.name, what, error });
            None
        }
    };
    // A `macro_rules!` or `macro` is lexed and compiled once, by its defining item's key; a
    // builtin or a proc macro has nothing to compile and is built for its call's shape.
    let declarative = allow_user_macros && matches!(mac.body, MacroBody::Rules(_) | MacroBody::Macro2 { .. });
    seen(def_key, src.input);
    let file = run.files.get(u32_to_usize(src.loc.file))?;
    // Path and byte offset always come from the same physical call site.
    let calling = file.path;
    let included = core::cell::Cell::new(None::<crate::included::TokenSource<'a>>);
    // The calling module's path, for `module_path!()`: a walked module's, or one a macro made.
    let made_info = run.made.get_with(shard_of_item_key(src.module), &src.module, |it| {
        (it.path, it.in_body)
    });
    let module_path: Option<&str> = match base.tree.by_key.get(&src.module) {
        Some(&i) => Some(base.tree.modules.get(i)?.path.as_str()),
        None => made_info.as_ref().map(|(path, _)| *path),
    };
    // A body's modules are made ones (crate::blocks): the call is in a body when its module or
    // one around it is a block's. A walked module is in no body.
    let in_body = made_info.map_or(false, |(_, in_body)| in_body);
    let host = || Host {
        library_keys: base.library_keys,
        cfg: base.cfg,
        blaze_edition: base.blaze_edition,
        file: ExpansionFile::new(file, src.loc.offset),
        package: base.shown_from,
        included: matches!(mac.body, MacroBody::BuiltinFn("include")).then_some(&included),
        krate: base.index,
        shown: core::cell::OnceCell::new(),
        call_name: src.name,
        call_shape: src.kind,
        module_path,
        in_body,
        sources: base.sources,
        // A host's answers (`file!()`'s text, a D111 finding) are kept with the crate.
        bump: home_bump,
    };
    let cfg_atom = |name: &str, value: Option<&str>| base.cfg.has_atom(name, value);
    // The crate's kept expansions ([`crate::expansions`]) are keyed by the ONE key of an
    // expansion, [`blaze_expand::call_key`]: the definition's content and site and the call's
    // tokens as shaped, made below once the call is (the body's lowering keys its calls by the
    // same function, so one call is one key in both layers). A function-like builtin has no
    // key: it is expanded each solve.
    let kept = base.kept;
    if kept.keeps() {
        part(ExpandPart::Kept, mac.name, src.input.len());
    }
    let keyed = kept.keeps() && expansion_keyable(mac.body, src.kind, runner);
    part(ExpandPart::Define, mac.name, 0);
    let written;
    let def: Kept<'_> = match run.prepares.get(def_key).filter(|_| declarative) {
        Some(kept) => kept,
        // Declarative definitions live in `run.prepares.alloc()` (which may be shared across all
        // crates in a stage, lifetime `'p: 'a`); non-declarative definitions stay in `home`.
        None if declarative => match base.keep_declarative(run.prepares, def_key, mac, def_krate, runner, def_edition, src.kind) {
            Ok(kept) => kept,
            Err(why) => {
                note(why);
                return None;
            }
        },
        None => match definition_of_in(mac, def_krate, runner, def_edition, src.kind, home) {
            Ok(def) => {
                written = def.with_library_macro(base.library_keys.contains(&Some(def_krate)));
                Kept::Written(&written)
            }
            // A proc macro with no runner key has no definition: said as its crate's module
            // that no runner knows, not as a macro this crate's solve did not read.
            Err(ExpandNote::NoDefinition { .. }) if matches!(mac.body, MacroBody::Proc { .. }) && runner.is_none() => {
                note(ExpandNote::ProcModule { macro_name: mac.name, why: ProcUnusable::NoRunner });
                return None;
            }
            Err(why) => {
                note(why);
                return None;
            }
        },
    };
    part(ExpandPart::LexInput, mac.name, src.input.len());
    // A function-like call's input is the stream inside its delimiters, its last token joint
    // with the closer when it touches it: the form the body's lowering copies out of the body
    // (blaze_expand::lex_inside), so one call is one key in both layers. An item macro's input
    // is the item, lexed as text of its own. A call written in an expansion takes its input as
    // that expansion's sealed tokens (crate::nested_input): each keeps its context, so a
    // `$crate` or a definition-site name passed down keeps its mark, and the key holds them.
    let mut input = match src.tokens {
        crate::nested_input::CallTokens::Expansion(tokens) => match tokens.copy_in(alloc) {
            Ok(stream) => stream,
            Err(error) => {
                note(ExpandNote::Expand { macro_name: mac.name, error: ExpandError::Stream { stream: None, error } });
                return None;
            }
        },
        crate::nested_input::CallTokens::Refused(error) => {
            note(ExpandNote::NestedInput { macro_name: mac.name, error });
            return None;
        }
        crate::nested_input::CallTokens::Text => match src.kind {
            CallShape::FnLike => match blaze_expand::lex_inside(src.input, edition, alloc) {
                Ok(stream) => stream,
                Err(error) => {
                    note(ExpandNote::Lex { macro_name: mac.name, what: Lexed::Input, error });
                    return None;
                }
            },
            CallShape::Attr | CallShape::Derive => lexed(src.input, Lexed::Input)?,
        },
    };
    part(ExpandPart::Shape, mac.name, 0);
    let input_tokens = input.len();
    // An item macro's input as its shape takes it: the item without the attribute (and the
    // attribute's arguments), or the item as a derive sees it. Each cfg atom the walk asks is
    // a read the call's key does not hold: kept with its answer.
    let mut asked = blaze_expand::kept::Asked::new_in(alloc);
    let mut asked_fits = true;
    let atom = &mut |name: &str, value: Option<&str>| {
        let answer = cfg_atom(name, value);
        if keyed && asked.push(name, value, answer).is_err() {
            asked_fits = false;
        }
        Ok::<bool, Infallible>(answer)
    };
    let item_note = |error: ItemAttrsError<Infallible>| note(ExpandNote::ItemAttrs { macro_name: mac.name, error });
    let (args, item): (Option<TokenStream<'_>>, TokenStream<'_>);
    let derive_facts;
    let call_of = match src.kind {
        CallShape::FnLike => {
            let site = match src.tokens {
                crate::nested_input::CallTokens::Expansion(tokens) => match tokens.start.checked_sub(1).and_then(|open| usize::try_from(open).ok()) {
                    Some(open) => match CallSite::before_open(tokens.of.stream, open, &mut input, edition) {
                        Ok(site) => site,
                        Err(error) => {
                            note(ExpandNote::Expand { macro_name: mac.name, error: ExpandError::Stream { stream: None, error } });
                            return None;
                        }
                    },
                    None => CallSite::root(edition),
                },
                crate::nested_input::CallTokens::Text | crate::nested_input::CallTokens::Refused(_) => CallSite::root(edition),
            };
            Call::fn_like(&input, site)
        }
        CallShape::Attr if src.implicit => {
            // D104: no attribute names the call; it stands outermost, so the item is all of
            // the input, each `#[cfg_attr]` applied (blaze-expand `ItemAttrs::implicit_call`).
            let made = match ItemAttrs::new(input).with_cfg_version(base.cfg.cfg_version_enabled()).implicit_call(atom) {
                Ok(made) => made,
                Err(error) => {
                    item_note(error);
                    return None;
                }
            };
            let site = made.call_site(edition);
            (args, item) = (made.args, made.item);
            Call::attr(args.as_ref(), &item, site)
        }
        CallShape::Attr => {
            // The attribute the lowering read is found by its path's words (blaze-expand
            // `same_path`), never by its text: an item an expansion wrote holds `$crate` where
            // the lowering's rendered text says `crate`, and spaces every token (tempo's
            // `#[$crate::linkme::distributed_slice(..)]` statics, 2026-11-17).
            let plant = base.sources.attr_plant();
            let named = lexed(src.name, Lexed::Path)?;
            let mut walk = ItemAttrs::new(input).with_cfg_version(base.cfg.cfg_version_enabled());
            let attr = loop {
                match walk.next(atom) {
                    Ok(NextAttr::Call { path, attr })
                        if match plant {
                            AttrPlant::None => walk.attr_is(attr.start..attr.end, &named),
                            AttrPlant::Spelling => same_spelling(&path, src.name),
                        } =>
                    {
                        break attr;
                    }
                    Ok(NextAttr::Call { .. }) => {}
                    // The lowering kept the item, so its cfg was true: no attribute left is
                    // the lowering and this walk disagreeing.
                    Ok(NextAttr::Removed | NextAttr::End) => {
                        note(ExpandNote::AttrNotFound { name: src.name });
                        return None;
                    }
                    Err(error) => {
                        item_note(error);
                        return None;
                    }
                }
            };
            let made = match walk.attr_call(attr) {
                Ok(made) => made,
                Err(error) => {
                    item_note(ItemAttrsError::Stream(error));
                    return None;
                }
            };
            let site = made.call_site(edition);
            (args, item) = (made.args, made.item);
            Call::attr(args.as_ref(), &item, site)
        }
        CallShape::Derive => {
            let mut derives = match ItemAttrs::new(input).with_cfg_version(base.cfg.cfg_version_enabled()).derives(atom) {
                Ok(Some(derives)) => derives,
                // The item's cfg is false: nothing of it is derived.
                Ok(None) => return Some((guard(DeclsBuilder::new(), home), None)),
                Err(error) => {
                    item_note(error);
                    return None;
                }
            };
            // Found by the path's words, as an attribute call is (the arm above).
            let plant = base.sources.attr_plant();
            let named = lexed(src.name, Lexed::Path)?;
            let Some((used_at, used)) = derives.uses.iter().enumerate().find(|(_, u)| match plant {
                AttrPlant::None => blaze_expand::same_path(&u.tokens, 0..u.tokens.len(), &named, 0..named.len()),
                AttrPlant::Spelling => same_spelling(&u.path, src.name),
            }) else {
                note(ExpandNote::AttrNotFound { name: src.name });
                return None;
            };
            derive_facts = derives.facts(used);
            let site = match derives.call_site(used_at, edition) {
                Ok(site) => site,
                Err(error) => {
                    item_note(ItemAttrsError::Stream(error));
                    return None;
                }
            };
            item = derives.input;
            Call::derive(&item, derive_facts, site)
        }
    };
    // The call's one key, before the work: the definition's identity and the call as shaped
    // (an attribute's item without it, a derive's item as it sees it: the cfg answers the walk
    // took are in those tokens, and in the entry's asked list too).
    // The key the expansion's own marks are sealed with before a call written in it takes its
    // tokens (as the body layer seals them, blaze-zir `body/by_name.rs`): every call has it, kept
    // or not, so a mark names the expansion it came from.
    let own_key = blaze_expand::call_key(def.def(), &call_of);
    let call_key = keyed.then(|| kept_call_key(kept, own_key, def.def(), &call_of));
    // A kept expansion is taken when its read list is answered today as it was: each cfg atom
    // the item walk asked, then each read the expansion made.
    let mut found: Option<blaze_expand::Expansion<'_>> = None;
    if let Some(key) = call_key {
        use crate::expansions::Lookup;
        // A cache hit skips expand_prepared, including its caller-edition check.
        if let Err(error) = blaze_expand::check_macro_allowed_for_cx(def.def(), &host()) {
            note(ExpandNote::Expand { macro_name: mac.name, error });
            return None;
        }
        match kept.lookup(key, mac.name, cfg_atom, |expansion| {
            #[cfg(feature = "build-script")]
            let held = match base.script {
                Some(out) => expansion.reads.hold(&crate::refused::Watched::new(host(), None).script(out), edition, alloc),
                None => expansion.reads.hold(&host(), edition, alloc),
            };
            #[cfg(not(feature = "build-script"))]
            let held = expansion.reads.hold(&host(), edition, alloc);
            Some(held == Ok(blaze_expand::Held::Holds))
        }, alloc) {
            Lookup::Missing => {}
            Lookup::Moved | Lookup::Serial => kept.moved(),
            Lookup::Found { earlier_idx, expansion } => {
                if let Err(error) = blaze_expand::check_generated_macros(expansion.nested.as_slice(), base.blaze_edition) {
                    note(ExpandNote::Expand { macro_name: mac.name, error });
                    return None;
                }
                kept.found(key, earlier_idx);
                found = Some(expansion);
            }
        }
    }
    let expansion = match found {
    Some(expansion) => expansion,
    None => {
    // A nested call of an eager builtin names a library builtin unless this crate defines a
    // macro of that name (then the name may be the crate's: refused, never guessed); the
    // library's own `#[rustc_builtin_macro]` definition (core's) is that builtin.
    let shadowed = |name: &str| {
        if run.shadowed_init.0.load(Ordering::Acquire) {
            let guard = run.shadowed_macros.0.read();
            if guard.initialized {
                return guard.names.binary_search(&name).is_ok();
            }
        }
        if base.tables.macros.values().any(|m| m.name == name && !matches!(m.body, MacroBody::BuiltinFn(b) if b == name)) {
            return true;
        }
        #[cfg(feature = "records")]
        if base.record_macros.map_or(false, |records| records.read(records.host.items.has_shadowing_macro(name)).unwrap_or(false)) {
            return true;
        }
        run.tables.any_macro(|m| m.name == name && !matches!(m.body, MacroBody::BuiltinFn(b) if b == name))
    };
    let nested_at = DefAt { site: DefSite { krate: def_krate, module: None }, edition: def_edition, export: Export::Exported, local_inner: LocalInner::No, transparency: None };
    let eager = EagerDriver {
        macro_name: mac.name,
        limit: eager_limit(base.root.head.recursion_limit, src.depth.saturating_add(1)),
        def_at: nested_at,
        shadowed: &shadowed,
        opaque_template: in_block_module && format_args_builtin,
        keep: home_bump,
        alloc,
    };
    let run_part = match mac.body {
        MacroBody::Rules(_) | MacroBody::Macro2 { .. } => ExpandPart::RunRules,
        MacroBody::BuiltinFn(_) => ExpandPart::RunBuiltin,
        MacroBody::BuiltinDerive { .. } | MacroBody::BuiltinOther(_) => ExpandPart::RunDerive,
        MacroBody::Proc { .. } => ExpandPart::RunProc,
    };
    part(run_part, mac.name, input_tokens);
    let watched = crate::refused::Watched::new(host(), Some(refused_env));
    #[cfg(feature = "build-script")]
    let expanded = match base.script {
        // Each refused `env!` read is noted: the cause a refusal names (`crate::refused`).
        Some(out) => eager.expand(def, &call_of, &watched.script(out)),
        None => eager.expand(def, &call_of, &watched),
    };
    #[cfg(not(feature = "build-script"))]
    let expanded = eager.expand(def, &call_of, &watched);
    let expansion = match expanded {
        Ok(expansion) => expansion,
        // A proc macro's run the host refused: the runner says why its module cannot run it
        // (the crate, and the module key asked or the load's error), or why its run stopped
        // (the path its sandbox refused, as the macro named it).
        Err(why) => {
            let module = if let ExpandNote::Expand { error: ExpandError::Host(HostError { ask: HostAsk::ProcMacro, .. }), .. } = why {
                base.sources.proc_macro_unusable(base.index, def.def())
            } else {
                None
            };
            match module {
                Some(why) => note(ExpandNote::ProcModule { macro_name: mac.name, why }),
                None => note(why),
            }
            return None;
        }
    };
    // Kept for the crate's next solve, unless a read of it cannot be asked again.
    if kept.keeps() {
        if call_key.is_some() {
            part(ExpandPart::Keep, mac.name, expansion.tokens.len());
        }
        kept.commit(crate::expansions::encode(
            call_key, false, &asked, asked_fits, &expansion, def.def(), &call_of, arena, home_bump,
        ));
    }
    expansion
    }
    };
    // A call whose expansion holds an error FAILED (the Reference, "Macros By Example": if no
    // rule matches, "an error is reported"): it writes nothing, and what it might have written
    // is unknown because of it, never absent (rules 19 and 54). Returning `None` stores it
    // refused (`FillCx::expand_call`, `crate::refused`); the note keeps the matcher's own reason.
    if let Some(failed) = blaze_expand::Failed::of(&expansion, home_bump) {
        note(ExpandNote::Failed { path: src.name, implicit: src.implicit, failed });
        return None;
    }
    for diagnostic in expansion.diagnostics.iter() {
        note(ExpandNote::Diagnostic { macro_name: mac.name, diagnostic: *diagnostic });
    }
    let here = base.key;
    // The column's input indexes are the call's text as written (drive.md): a
    // fn-like call's input is that text; an item macro's is the item its walk made, matched to
    // the written item from its end (blaze-expand `align_suffix`). Lexed as `lexed` lexed it.
    // A call written in an expansion: its input's tokens indexed as written are the words the
    // outer renderer placed them at (crate::nested_input::InputTokens::written), never the
    // text lexed again.
    let nested_words;
    let mut aligned;
    let written_input = match (call_of.kind, src.tokens) {
        (CallKind::FnLike { .. }, crate::nested_input::CallTokens::Expansion(tokens)) => {
            nested_words = tokens.written(alloc);
            Some(nested_words.as_slice())
        }
        (CallKind::FnLike { .. }, _) => None,
        (CallKind::Attr { item, .. } | CallKind::Derive { item, .. }, crate::nested_input::CallTokens::Expansion(tokens)) => {
            let whole = match tokens.copy_in(alloc) {
                Ok(whole) => whole,
                Err(error) => {
                    note(ExpandNote::Expand { macro_name: mac.name, error: ExpandError::Stream { stream: None, error } });
                    return None;
                }
            };
            let words = tokens.written(alloc);
            aligned = blaze_expand::origin_column::align_suffix(item, &whole, alloc);
            for at in aligned.iter_mut() {
                *at = at.and_then(|pos| usize::try_from(pos).ok().and_then(|ix| words.get(ix).copied().flatten()));
            }
            Some(aligned.as_slice())
        }
        (CallKind::Attr { item, .. } | CallKind::Derive { item, .. }, _) => {
            let written = lexed(src.input, Lexed::Input)?;
            aligned = blaze_expand::origin_column::align_suffix(item, &written, alloc);
            Some(aligned.as_slice())
        }
    };
    part(ExpandPart::Render, mac.name, expansion.tokens.len());
    // `placed`, `words`, `roots` and the rendered string live in the call's resettable scratch
    // (`alloc`). Only if lowering actually encounters a nested macro call, an attribute-value
    // call, an inline module, or a body that may write a block module are `sealed`, `placed` and
    // `words` materialized into `home_bump` via `FragmentTokens::Lazy` (rule 11).
    let mut placed: GuardedVec<'_, (u32, u32, u32)> = GuardedVec::with_capacity_in(expansion.tokens.len(), alloc);
    let mut roots: GuardedVec<'_, (u32, CrateItemKey)> = GuardedVec::new_in(alloc);
    let mut too_large = false;
    let mut words: GuardedVec<'_, Option<u32>> = GuardedVec::with_capacity_in(expansion.tokens.len(), alloc);
    let mut token_rec = TokenRecorder::with_capacity_in(expansion.tokens.len(), edition, alloc);
    let rendered = render_with(
        &expansion.tokens,
        Some(here),
        |at| expansion.non_transparent_mark(at).map(|mark| mark.site.krate),
        &mut |token, start, end, root| match (u32::try_from(token), u32::try_from(start), u32::try_from(end), u32::try_from(placed.len())) {
            (Ok(token), Ok(start), Ok(end), Ok(place)) => {
                if let Some(root) = root {
                    roots.push((place, root));
                }
                placed.push((start, end, token));
            }
            (Err(_), _, _, _) | (_, Err(_), _, _) | (_, _, Err(_), _) | (_, _, _, Err(_)) => too_large = true,
        },
        Some(&mut words),
        Some(&mut token_rec),
        alloc,
    );
    let rendered = match rendered {
        Ok(rendered) => rendered,
        Err(foreign) => {
            note(ExpandNote::ForeignDollarCrate { macro_name: mac.name, krate: foreign.krate });
            return None;
        }
    };
    if too_large {
        note(ExpandNote::NestedInput { macro_name: mac.name, error: crate::nested_input::NestedInputError::TooLarge });
        return None;
    }
    let recorded_cols = token_rec.finish(rendered.as_str());
    // How many `crate`s the text writes for another crate's `$crate`, plus any foreign
    // `local_inner_macros` marks: such a text is read only with its marks (crate::crate_roots).
    let roots_written = roots_written_for(&roots, &expansion, here);
    let in_block = run.made
        .get_with(shard_of_item_key(src.module), &src.module, |m| {
            m.origin.is_block()
        })
        .unwrap_or(false);
    // Fast-path statement-position calls (`assert!`, `debug_assert!`, `panic!`, etc.) in
    // resettable `call_scratch`: if outlining fails and `statements_as_items` yields no items (or
    // refuses), return without ever building `origin_column` or copying `rendered`/`Outline` into
    // `home_bump` (saves ~15% of all expansion renders & outlines on `core`).
    part(ExpandPart::Outline, mac.name, rendered.len());
    let (slab, projected) = match outline_expansion(
        &expansion, &rendered, recorded_cols.as_ref(), &placed, edition, file.outline.verification(), alloc,
    ) {
        Ok(result) => result,
        Err(error) => {
            note(expansion_outline_note(mac.name, error, home_bump));
            return None;
        }
    };
    // The renderer normalizes whitespace. File offsets must index the original bytes.
    // A real include has a separate file outline. Script outputs never hit Host::include.
    let included = match included.get().filter(|source| source.supplied(&expansion.reads)) {
        Some(source) => {
            let unreadable = || note(ExpandNote::Expand {
                macro_name: mac.name,
                error: ExpandError::Host(HostError { ask: HostAsk::Include, why: HostWhy::Unreadable }),
            });
            let Ok(raw) = core::str::from_utf8(source.bytes) else {
                unreadable();
                return None;
            };
            let Some((index, file)) = register_file(base, run, source.path, FileUse::Include, || Some(raw)) else {
                unreadable();
                return None;
            };
            Some((index, file))
        }
        None => None,
    };
    // included_tokens inherits the call's non-transparent context even without
    // a foreign root or local_inner_macros. Losing that column must also fail.
    let needs_column = roots_written > 0 || (included.is_some() && expansion.tokens.contexts().iter().any(|node| {
        node.mark.transparency != blaze_expand::Transparency::Transparent
    }));
    let mut pre_block_items: Option<(GuardedString<'_>, GuardedVec<'_, crate::crate_roots::Copied>, GuardedVec<'_, u32>)> = None;
    if in_block && projected.has_surface_errors() {
        part(ExpandPart::Lower, mac.name, rendered.len());
        let statements = included.map_or(rendered.as_str(), |(_, file)| file.text);
        match crate::expanded_blocks::statements_as_items(statements, call, alloc) {
            Ok(None) => return Some((guard(DeclsBuilder::new(), home), None)),
            Ok(Some((items, copies, synthetic_blocks))) => {
                pre_block_items = Some((items, copies, synthetic_blocks));
            }
            Err(refused) => {
                note(ExpandNote::NotItems { macro_name: mac.name, message: refused.message() });
                return Some((guard(DeclsBuilder::new(), home), None));
            }
        }
    }
    let input_index = match written_input {
        Some(map) => blaze_expand::origin_column::InputIndex::Aligned(map),
        None => blaze_expand::origin_column::InputIndex::AsWritten,
    };
    let shape = match src.kind {
        CallShape::FnLike => blaze_expand::origin_column::InputShape::Inside,
        CallShape::Attr | CallShape::Derive => blaze_expand::origin_column::InputShape::Whole,
    };
    // Each include owns an expansion even when several calls share one file.
    // Its outline, input spans and origins must index the same physical bytes.
    // Match the lexer and BOM handling of blaze-expand's included_tokens.
    if let Some((_, source)) = included {
        let (raw, prefix) = match source.text.strip_prefix('\u{feff}') {
            Some(raw) => (raw, 3u32),
            None => (source.text, 0u32),
        };
        let spans = match blaze_expand::origin_column::input_places(raw, blaze_expand::origin_column::InputShape::Whole, call_of.site.edition, alloc) {
            Ok(spans) => spans,
            Err(error) => {
                note(ExpandNote::Lex { macro_name: mac.name, what: Lexed::Input, error });
                return None;
            }
        };
        if spans.len() != expansion.tokens.len() {
            let error = crate::expansion_origins::OriginsError::Places {
                call, tokens: u32::try_from(expansion.tokens.len()).unwrap_or(u32::MAX),
                places: u32::try_from(spans.len()).unwrap_or(u32::MAX),
            };
            note(ExpandNote::RootsLost { macro_name: mac.name, lost: crate::crate_roots::RootsLost::NoOrigins { error } });
            return None;
        }
        let mut unique = 0usize;
        let mut root = 0usize;
        for i in 0..placed.len() {
            let token = placed.get(i)?.2;
            // The renderer places a paired `$crate` once, at the dollar. Its root
            // must cover the keyword as well, including any intervening trivia.
            let first = u32_to_usize(token);
            let width = expansion.tokens.dollar_crate_len(first).unwrap_or(1);
            let Some(range) = first.checked_add(width).and_then(|end| spans.get(first..end)) else {
                note(ExpandNote::NestedInput { macro_name: mac.name, error: crate::nested_input::NestedInputError::TooLarge });
                return None;
            };
            // dollar_crate_len returns one or two tokens for a recognized root.
            let (lo, hi) = (range.first()?.0, range.last()?.1);
            let (Some(lo), Some(hi)) = (prefix.checked_add(lo), prefix.checked_add(hi)) else {
                note(ExpandNote::NestedInput { macro_name: mac.name, error: crate::nested_input::NestedInputError::TooLarge });
                return None;
            };
            // A lifetime or doc comment may give several tokens one span.
            let previous = unique.checked_sub(1).and_then(|at| placed.get(at));
            if previous.map(|p| (p.0, p.1)) != Some((lo, hi)) {
                *placed.get_mut(unique)? = (lo, hi, token);
                unique += 1;
            }
            if let Some((index, _)) = roots.get_mut(root) {
                if u32_to_usize(*index) == i {
                    let Ok(placed_index) = u32::try_from(unique - 1) else {
                        note(ExpandNote::NestedInput { macro_name: mac.name, error: crate::nested_input::NestedInputError::TooLarge });
                        return None;
                    };
                    *index = placed_index;
                    root += 1;
                }
            }
        }
        placed.truncate(unique);
    }
    let origin_column = crate::expansion_origins::column_of(
        call, &placed, &roots, &slab.0.file.origin_map, input_index, (&expansion.tokens, own_key.0), alloc,
    );
    drop(slab);
    let rendered_text = included.map_or_else(|| keep(rendered.as_str(), home_bump), |(_, source)| source.text);
    let (text, made, column, moved_copies, synthetic_blocks): (
        &'a str,
        &'a ExpansionText<'a>,
        Option<blaze_expand::origin_column::OriginsRef<'a>>,
        Option<GuardedVec<'_, crate::crate_roots::Copied>>,
        GuardedVec<'_, u32>,
    ) =
        if let Some((items_str, copies, synthetic_blocks)) = pre_block_items {
            let items: &'a str = keep(items_str.as_str(), home_bump);
            let raw_origins = origin_column
                .and_then(|column| crate::expansion_origins::write_bytes(call, src.place, shape, src.name, src.implicit, &column, alloc));
            let raw_origins_ref: Result<&[u8], crate::expansion_origins::OriginsError> = raw_origins.as_deref().map_err(|&e| e);
            let raw_col = match crate::crate_roots::column_in(&raw_origins_ref) {
                Ok(col) => Some(col),
                Err(lost) if needs_column => {
                    note(ExpandNote::RootsLost { macro_name: mac.name, lost });
                    return None;
                }
                Err(_) => None,
            };
            let origins: Result<&'a [u8], crate::expansion_origins::OriginsError> = match raw_col {
                Some(column) => match crate::crate_roots::remap(column, &copies, alloc) {
                    Ok(moved) => crate::expansion_origins::write_bytes(call, src.place, shape, src.name, src.implicit, &moved, alloc)
                        .map(|bytes| &*home_bump.alloc_slice_copy(&bytes)),
                    Err(error) if needs_column => {
                        note(ExpandNote::RootsLost { macro_name: mac.name, lost: crate::crate_roots::RootsLost::Column { error } });
                        return None;
                    }
                    Err(_) => Err(crate::expansion_origins::OriginsError::Rewritten { what: "a call's statements read as items" }),
                },
                None => Err(crate::expansion_origins::OriginsError::Rewritten { what: "a call's statements read as items" }),
            };
            let mut rewritten = ExpansionText::new(items, outline(items, edition, home), origins);
            rewritten.copied_file = included.map(|(file, _)| file);
            let again: &'a ExpansionText<'a> = home_bump.alloc_val(rewritten);
            let column = match (raw_col, again.column) {
                (Some(_), Ok(moved)) => Some(moved),
                (Some(_), Err(lost)) if needs_column => {
                    note(ExpandNote::RootsLost { macro_name: mac.name, lost });
                    return None;
                }
                (None, _) | (Some(_), Err(_)) => None,
            };
            if let Some(error) = again.outline.errors().first() {
                note(ExpandNote::NotItems { macro_name: mac.name, message: again.outline.message(error) });
                return Some((guard(DeclsBuilder::new(), home), None));
            }
            (items, again, column, Some(copies), synthetic_blocks)
        } else {
            let origins: Result<&'a [u8], crate::expansion_origins::OriginsError> = origin_column
                .and_then(|column| crate::expansion_origins::write_bytes(call, src.place, shape, src.name, src.implicit, &column, alloc))
                .map(|bytes| &*home_bump.alloc_slice_copy(&bytes));
            let rendered_outline = included.map_or_else(|| projected.copy_surface_outline(home), |(_, source)| source.outline.copy_in(home));
            let made: &'a ExpansionText<'a> = home_bump.alloc_val(ExpansionText::new(rendered_text, rendered_outline, origins));
            part(ExpandPart::Lower, mac.name, rendered_text.len());
            let column = match made.column {
                Ok(column) => Some(column),
                Err(lost) if needs_column => {
                    note(ExpandNote::RootsLost { macro_name: mac.name, lost });
                    return None;
                }
                Err(_) => None,
            };
            if let Some(error) = made.outline.errors().first() {
                note(ExpandNote::NotItems { macro_name: mac.name, message: made.outline.message(error) });
            }
            (rendered_text, made, column, None, GuardedVec::new_in(alloc))
        };
    // Materialize `ExpansionTokens` into `home_bump` AT MOST ONCE, ONLY when a consumer needs it.
    let cached_tokens: core::cell::OnceCell<crate::nested_input::ExpansionTokens<'a>> = core::cell::OnceCell::new();
    let get_tokens = || -> crate::nested_input::ExpansionTokens<'a> {
        *cached_tokens.get_or_init(|| {
            let mut sealed = expansion.tokens.clone_in(home);
            sealed.seal(own_key.0);
            let sealed: &'a TokenStream<'a> = home_bump.alloc_val(sealed);
            let placed_home: &'a [(u32, u32, u32)] = home_bump.alloc_slice_copy(&placed);
            let words_home: &'a [Option<u32>] = home_bump.alloc_slice_copy(&words);
            let base = crate::nested_input::ExpansionTokens { stream: sealed, text: rendered_text, places: placed_home, words: words_home };
            match moved_copies.as_deref() {
                Some(copies) => base.moved(text, copies, home_bump),
                None => base,
            }
        })
    };
    let (at, dir, written, copies) = match included {
        Some((file, source)) => {
            let at = match moved_copies.as_deref() {
                None => Where::File(file),
                Some(_) => Where::Expansion(Loc { file, offset: 0 }),
            };
            let copies: Option<(u32, &[crate::crate_roots::Copied])> = moved_copies.as_deref().map(|ranges| (0u32, ranges));
            (at, Some(containing_dir(source.path)), source.path, copies)
        }
        None => (Where::Expansion(src.loc), run.tables.included_dir(call), calling, None),
    };
    let place = Made {
        text, outline: &made.outline, at, place: At::Expansion(call), dir, written, copies,
        marks: column.map(|column| crate::crate_roots::TextMarks { text, column }),
        tokens: FragmentTokens::LazyDeferBody(&get_tokens), synthetic_blocks: &synthetic_blocks,
    };
    let fragment = Fragment {
        synthetic_blocks: place.synthetic_blocks,
        tokens: place.tokens,
        module: src.module,
        owner: call,
        text: place.text,
        outline: place.outline,
        items: None,
        at: place.at,
        depth: src.depth.saturating_add(1),
        made: included.is_some(),
        members_of: src.owner,
        written: place.written,
        kept: None,
        marks: place.marks,
    };
    let mut out = crate::task::lower_with_copies(
        LowerCx {
            krate: base.key, tools: &base.root.tools, edition: base.edition, cfg: base.cfg, walked: base.tree,
            procs: base.expansion_procs(), entry: false, harness: base.proc_macro && src.module == base.root.head.root_module,
            order: base.sources.attr_order(),
        },
        fragment, place.copies, alloc, alloc, home_bump,
    );
    // Entered only by a call that makes modules: one that makes none stays in `Lower` for the
    // few moves below (what the part costs is what `make_modules` does: a module's file read,
    // outlined and lowered).
    let mods = core::mem::replace(&mut out.mods_made, GuardedVec::new_in(home));
    let mut bodies = core::mem::replace(&mut out.bodies, GuardedVec::new_in(home));
    for body in bodies.iter_mut() {
        body.included_dir = place.dir;
    }
    if !mods.is_empty() {
        part(ExpandPart::Modules, mac.name, mods.len());
        make_modules(base, run, src.module, &mods, place, src.depth.saturating_add(1), &mut bodies, alloc);
    }
    let decls = core::mem::replace(&mut out.decls, guard(DeclsBuilder::new(), home));
    part(ExpandPart::Tables, mac.name, 0);
    add_lowered(run, call, place.place, place.dir, out);
    part(ExpandPart::Blocks, mac.name, bodies.len());
    discover(&bodies, Some(HeldBodyWriter { call, made }), Some(&get_tokens));
    Some((decls, Some(made)))
}

/// What [`ExpandNote`]s and part marks name a keep call's expansion by: no macro made it.
const KEPT_ITEM_NAME: &str = "kept item";

/// The builtin function-like macros whose expansion holds no token of their input (blaze-surface
/// macro_def.rs `BuiltinFn`): a literal, `Option`'s path with one, or nothing. A call of one in a
/// block declares nothing there, whatever its input ([`expand_call`]). `format_args!`,
/// `assert!`, `panic!`, `asm!`, `cfg_select!` and the rest place their input's expressions in
/// their output, and are asked by it.
const LITERAL_BUILTINS: [&str; 15] = [
    "concat",
    "concat_bytes",
    "stringify",
    "env",
    "option_env",
    "cfg",
    "line",
    "column",
    "file",
    "module_path",
    "compile_error",
    "include_str",
    "include_bytes",
    "trace_macros",
    "log_syntax",
];

/// The expansion of keep call `call` (`src`), its item kept after the attributes written after
/// its derives ([`crate::cells::KEEP_ITEM`], attr-bang-kind-2): the call's input, the item as
/// written, lowered as the call's fragment with [`Fragment::kept`] set to the names the calls
/// before it answered ([`CallSrc::answered`]), so what the calling fragment sent is not sent
/// again and the item's next stage is (attr-order-1: its later derives, its later names).
/// Its names are declared as an attribute macro's that returned the item would be; the item's
/// key is under the call's (as any expansion's).
fn keep_item<'a, S: SourceTexts<'a>>(
    base: &Base<'_, 'a, S>,
    run: &Run<'a, '_, '_>,
    call: ItemKey,
    src: CallSrc<'a>,
    part: PartMark<'_>,
    keep: KeepAs,
    note: &dyn Fn(ExpandNote<'a>),
    discover: DiscoverBodies<'_, 'a>,
) -> Option<(Guarded<'a, DeclsBuilder<'a, &'a str>>, Option<&'a ExpansionText<'a>>)> {
    let alloc = base.alloc;
    let bump = base.bump;
    let text = src.input;
    let name = match keep {
        KeepAs::Item => KEPT_ITEM_NAME,
        KeepAs::Harness => HARNESS_NAME,
    };
    let kept_tokens = match src.tokens {
        crate::nested_input::CallTokens::Text => None,
        crate::nested_input::CallTokens::Expansion(input) => Some(input.of),
        crate::nested_input::CallTokens::Refused(error) => {
            note(ExpandNote::NestedInput { macro_name: name, error });
            return None;
        }
    };
    // Its origins: the identity column and the entry the call is at, the item itself
    // (expansion_origins.rs `kept`), so a head it declares is covered by that entry's check.
    // When the kept item was written by a parent expansion (`At::Expansion(parent_call)`), carry
    // the parent's `TextMark`s (including `root_mark` for cross-crate `$crate`) into the kept
    // item's column and lowering; multi-stage `KEEP_ITEM` chains inherit them level by level.
    // The harness's text is blaze's own, no slice of any written text: no column, its tokens
    // read at the module with no marks (front2 item_site.rs `marks_of_column`: `Rewritten` is
    // `None`), a finding in it filed at its own place.
    let parent_column = match (keep, src.place.and_then(|p| p.text)) {
        (KeepAs::Item, Some(At::Expansion(parent_call))) => run.expansions
            .get_with(shard_of_item_key(parent_call), &parent_call, |e| {
                e.made.map(|parent| parent.column.map(|column| crate::crate_roots::TextMarks { text: parent.text, column }))
            })
            .flatten(),
        (KeepAs::Item, Some(At::File(_)) | None) | (KeepAs::Harness, _) => None,
    };
    let parent_marks = match parent_column.transpose() {
        Ok(marks) => marks,
        Err(crate::crate_roots::RootsLost::NoOrigins {
            error: crate::expansion_origins::OriginsError::Rewritten { .. } | crate::expansion_origins::OriginsError::Unplaced { .. },
        }) => None,
        Err(lost) => {
            note(ExpandNote::RootsLost { macro_name: name, lost });
            return None;
        }
    };
    let origins = match keep {
        KeepAs::Item => crate::expansion_origins::kept(call, src.place, text, src.name, base.edition, parent_marks, bump),
        KeepAs::Harness => Err(crate::expansion_origins::OriginsError::Rewritten { what: "a proc-macro crate's harness (`_DECLS`)" }),
    };
    let made: &'a ExpansionText<'a> = bump.alloc_val(ExpansionText::new(text, outline(text, base.edition, alloc), origins));
    let marks = match (parent_marks, made.column) {
        (None, _) => None,
        (Some(_), Ok(column)) => Some(crate::crate_roots::TextMarks { text, column }),
        (Some(_), Err(lost)) => {
            note(ExpandNote::RootsLost { macro_name: name, lost });
            return None;
        }
    };
    if let Some(error) = made.outline.errors().first() {
        note(ExpandNote::NotItems { macro_name: name, message: made.outline.message(error) });
        return None;
    }
    let fragment = Fragment {
        synthetic_blocks: &[],
        module: src.module,
        owner: call,
        text,
        outline: &made.outline,
        items: None,
        at: Where::Expansion(src.loc),
        depth: src.depth.saturating_add(1),
        made: false,
        members_of: src.owner,
        written: src.written,
        // The names of the item the calls before this one answered (attr-order-1): the item's
        // attribute walk goes on from the next. The harness is no item's: a plain fragment.
        kept: match keep {
            KeepAs::Item => Some(src.answered),
            KeepAs::Harness => None,
        },
        // When written by a parent expansion, the kept item carries its parent's marks
        // (including `root_mark` for `$crate`); for a file-written item, `None`.
        marks,
        // A slice of the calling text: written in an expansion, its calls take their inputs
        // from that expansion's tokens, placed in the same text.
        tokens: FragmentTokens::from_option(kept_tokens),
    };
    let mut out = lower_in(
        LowerCx { krate: base.key, tools: &base.root.tools, edition: base.edition, cfg: base.cfg, walked: base.tree, procs: base.expansion_procs(), entry: false, harness: base.proc_macro && src.module == base.root.head.root_module && keep == KeepAs::Item, order: base.sources.attr_order() },
        fragment,
        alloc,
        bump,
    );
    // A struct, an enum or a union makes no module; moved as `expand_decls` moves them so a
    // change there stays one shape.
    let mods = core::mem::replace(&mut out.mods_made, GuardedVec::new_in(alloc));
    let dir = run.tables.included_dir(call);
    let place = Made { copies: None, text, outline: &made.outline, at: Where::Expansion(src.loc), place: At::Expansion(call), dir, written: src.written, marks, tokens: FragmentTokens::from_option(kept_tokens), synthetic_blocks: &[] };
    let mut bodies = core::mem::replace(&mut out.bodies, GuardedVec::new_in(alloc));
    for body in bodies.iter_mut() { body.included_dir = dir; }
    make_modules(base, run, src.module, &mods, place, src.depth.saturating_add(1), &mut bodies, alloc);
    let decls = core::mem::replace(&mut out.decls, guard(DeclsBuilder::new(), alloc));
    // The harness declares no name: rustc writes `_DECLS` def-site, so no path of the crate
    // reaches it. Its text, key and body are the call's (`add_lowered` below), named by its
    // key alone (task/lower.rs `proc_macro_decls_key`).
    let decls = match keep {
        KeepAs::Item => decls,
        KeepAs::Harness => guard(DeclsBuilder::new(), alloc),
    };
    part(ExpandPart::Tables, name, 0);
    add_lowered(run, call, At::Expansion(call), dir, out);
    part(ExpandPart::Blocks, name, bodies.len());
    discover(&bodies, Some(HeldBodyWriter { call, made }), None);
    Some((decls, Some(made)))
}

/// What [`keep_item`] lowers: a derived item kept after its derives, or a proc-macro crate's
/// harness (D175).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum KeepAs {
    Item,
    Harness,
}

/// What [`ExpandNote`]s and part marks name a proc-macro harness's expansion by.
const HARNESS_NAME: &str = "proc-macro harness";

/// The most nested lexical block-local item bodies [`make_blocks`] descends into from any
/// starting body, kept independent of macro expansion depth (rule 18).
const MAX_BLOCK_DEPTH: u32 = 192;

struct PreparedBlock<'a, 'o> {
    call: ItemKey,
    made: &'a ExpansionText<'a>,
    marks: Option<crate::crate_roots::TextMarks<'a>>,
    copies: GuardedVec<'o, crate::crate_roots::Copied>,
    synthetic_blocks: GuardedVec<'o, u32>,
    out: Lowered<'a, 'a, 'o>,
}

/// Only the wrapper is independent of the run. Module limits, file reads and
/// diagnostics depend on the exact prefix already published by the DFS.
fn prepare_block<'a, 'o>(
    cx: LowerCx<'_, 'a, Tree<'a, 'a>>,
    (body, block_depth): (&crate::task::BodySrc<'a>, u32),
    call_part: Option<Result<&'a [u8], crate::expansion_origins::OriginsError>>,
    output: Alloc<'o>,
    scratch: Alloc<'_>,
    bump: Bump<'a>,
) -> Option<Result<PreparedBlock<'a, 'o>, NamesNote<'a>>> {
    use crate::expansion_origins::OriginsError;

    if u32::try_from(body.text.len()).is_err() {
        return Some(Err(NamesNote::Made { name: crate::blocks::BLOCK_MODULE, at: body.loc, note: MadeNote::TooMany }));
    }
    let nested = with alloc = scratch { blaze_zir::nested::scan(body.text) };
    // An unbalanced body is the parser's error to report; nothing is read from it.
    // A block is a module when it holds an item that makes one (its head is made in the
    // block's module by the ordinary code; front2's `Locals::keep` derives the same module
    // key with `blocks::block_modules`) or a statement call (what it declares is known
    // once it is expanded: crate::expanded_blocks), or a local fn, const or static whose
    // own body writes a block (`NestedItem::body_writes`: the item is then the block
    // module's, and its body comes back to this loop with the module's items' bodies).
    if nested.end != blaze_zir::nested::NestedEnd::Whole || !nested.writes() {
        return None;
    }
    if block_depth >= MAX_BLOCK_DEPTH {
        return Some(Err(NamesNote::Made { name: crate::blocks::BLOCK_MODULE, at: body.loc, note: MadeNote::TooMany }));
    }
    let mut copies: GuardedVec<'_, crate::crate_roots::Copied> = GuardedVec::new_in(output);
    let mut synthetic_blocks: GuardedVec<'_, u32> = GuardedVec::new_in(output);
    let rendered = crate::blocks::module_text_with_blocks(body.text, &nested, &mut |c| copies.push(c), &mut synthetic_blocks, scratch);
    let text: &'a str = bump.alloc_str(&rendered);
    let call = crate::task::key_of(cx.krate, body.key, "blocks", "", 0);
    // Copied tokens keep their indexes in the writing call's input, even when this
    // body came from another block module on the work list. Remap only their places.
    let origins = (|| {
        let of = body.marks.ok_or(OriginsError::Rewritten { what: "a block's module text" })?;
        let call_part = call_part.ok_or(OriginsError::Unplaced { call })??;
        let at = crate::expansion_origins::offset_in(of.text, body.text).ok_or(OriginsError::InputNotInText { call })?;
        let column_error = |error| OriginsError::Column { call: Some(call), error };
        let mut shifted = GuardedVec::with_capacity_in(copies.len(), scratch);
        for c in copies.iter() {
            let from = at.checked_add(c.from).ok_or_else(|| column_error(blaze_expand::origin_column::ColumnError::TooLarge {
                at: u32_to_usize(at).saturating_add(u32_to_usize(c.from)),
            }))?;
            shifted.push(crate::crate_roots::Copied { from, ..*c });
        }
        let column = crate::crate_roots::remap(of.column, &shifted, scratch).map_err(column_error)?;
        with alloc = scratch {
            let mut bytes = guard(Vec::from_slice(call_part), scratch);
            column.write(&mut bytes.0).map_err(column_error)?;
            Ok(&*bump.alloc_slice_copy(&bytes.0))
        }
    })();
    let made: &'a ExpansionText<'a> = bump.alloc_val(ExpansionText::new(text, outline(text, cx.edition, bump.alloc()), origins));
    let marks = match (body.marks, made.column) {
        (None, _) => None,
        (Some(_), Ok(column)) => Some(crate::crate_roots::TextMarks { text, column }),
        (Some(_), Err(lost)) => {
            return Some(Err(NamesNote::Expand {
                call,
                at: Some(body.loc),
                note: ExpandNote::RootsLost { macro_name: crate::blocks::BLOCK_MODULE, lost },
            }));
        }
    };
    let fragment = Fragment {
        synthetic_blocks: &synthetic_blocks,
        module: body.module,
        owner: call,
        text,
        outline: &made.outline,
        items: None,
        at: Where::Expansion(body.loc),
        depth: body.depth,
        made: false,
        members_of: None,
        written: body.written,
        kept: None,
        marks,
        // Outer::Module emits only synthetic mod headers with cfg gates here.
        // All copied calls and item bodies are INSIDE them, lowered during commit.
        tokens: FragmentTokens::None,
    };
    let out = crate::task::lower_in_out(cx, fragment, output, scratch, bump);
    Some(Ok(PreparedBlock { call, made, marks, copies, synthetic_blocks, out }))
}

struct BlockSource<'a> {
    call_part: Option<Result<&'a [u8], crate::expansion_origins::OriginsError>>,
    copied_file: Option<u32>,
}

impl<'a> BlockSource<'a> {
    fn of(writer: Option<HeldBodyWriter<'a>>) -> Self {
        Self {
            call_part: writer.map(|w| w.made.origins.and_then(crate::expansion_origins::split).map(|(call, _)| call)),
            copied_file: writer.and_then(|w| w.made.copied_file),
        }
    }
}

/// Makes the modules of the blocks of `bodies` that hold an `impl` ([`crate::blocks`]): each
/// body's text is scanned once by syntax; one that writes an impl in a block gets a fragment
/// under the key `(body, "blocks")`, lowered like an expansion's, whose modules are made
/// modules of the body's module: their impls land in the crate's tables with every other
/// impl, their members' bodies are bodies. The fragment's own declarations (its outermost
/// block's module) are given to no module: no name reaches a block from outside it. A body
/// lowered inside a block's module is scanned in turn: a work list, no recursion.
fn make_blocks<'a, S: SourceTexts<'a>, P: Par>(
    base: &Base<'_, 'a, S>,
    run: &Run<'a, '_, '_>,
    bodies: &[crate::task::BodySrc<'a>],
    source: BlockSource<'a>,
    scratch: Alloc<'_>,
    deferred_tokens: Option<&dyn Fn() -> crate::nested_input::ExpansionTokens<'a>>,
    parallel: Option<(&P, Bump<'a>)>,
) {
    let BlockSource { call_part, copied_file } = source;
    let alloc = base.alloc;
    let bump = base.bump;
    let mut work: GuardedVec<'_, (crate::task::BodySrc<'a>, u32, Option<u32>)> = GuardedVec::with_capacity_in(bodies.len(), scratch);
    work.extend(bodies.iter().map(|&b| (b, 0u32, copied_file)));
    // The prepared prefix mirrors the bottom of the original LIFO stack. New
    // children go above it and must all commit before the next prepared sibling.
    let mut ready = GuardedVec::new_in(scratch);
    let mut inputs: GuardedVec<'_, (crate::task::BodySrc<'a>, u32)> = GuardedVec::new_in(scratch);
    let (krate, edition, tools, cfg, walked, procs) = (base.key, base.edition, base.root.tools.as_slice(), base.cfg, base.tree, base.expansion_procs());
    let order = base.sources.attr_order();
    let context = || LowerCx { krate, tools, edition, cfg, walked, procs, entry: false, harness: false, order };
    while !work.is_empty() {
        if let Some((par, shared)) = parallel.filter(|_| work.len().saturating_sub(ready.len()) >= 4) {
            // The token streams may refer to the serial allocator. Strip them
            // before dispatch and retain the original body for lazy token moves.
            inputs.clear();
            inputs.extend(work.iter().skip(ready.len()).map(|&(mut body, depth, _)| {
                body.tokens = None;
                (body, depth)
            }));
            let wave = inputs.as_slice();
            par.map(wave.len(), |i| {
                let (body, depth) = wave.get(i)?;
                crate::task::Scratch::run(&|work| par.call_scratch(work), Arena::of(shared), |arena| {
                    prepare_block(context(), (body, *depth), call_part, shared.alloc(), arena.alloc(), shared)
                        .map(|result| {
                            // Uncommitted slots still own the prepared block on unwind.
                            let slot = with alloc = shared.alloc() { blaze_own::cap::Box::new(result) };
                            LinearGuard::new(slot, blaze_own::cap::Box::drop_in_bump)
                        })
                })
            }, &mut ready);
        }
        let Some((body, block_depth, copied_file)) = work.pop() else { break };
        let mut prepared = if let Some((_, shared)) = parallel.filter(|_| work.len() < ready.len()) {
            let Some(Some(slot)) = ready.pop() else { continue };
            Some(with alloc = shared.alloc() { LinearGuard::dismiss(slot).into_inner() })
        } else {
            None
        };
        // No worker runs while the coordinator commits. Scratch for a small
        // serial scan and for making child modules can reset after this body.
        let mut commit = |scratch: Alloc<'_>| {
            let result = match prepared.take() {
                Some(result) => Some(result),
                None => prepare_block(context(), (&body, block_depth), call_part, scratch, scratch, bump),
            };
            let PreparedBlock { call, made, marks, copies, synthetic_blocks, mut out } = match result {
                None => return,
                Some(Err(note)) => {
                    run.note(note);
                    return;
                }
                Some(Ok(block)) => block,
            };
            let text = made.text;
            // Keep token copies body-relative. Only locations use file coordinates.
            // An external module in this batch starts a different file.
            let file_start = if copied_file == Some(body.loc.file) {
                Some(body.loc.offset)
            } else {
                run.files.get(u32_to_usize(body.loc.file))
                    .and_then(|file| crate::expansion_origins::offset_in(file.text, body.text))
            };
            // A body a macro wrote: the tokens that placed its text move with the same slices, so a
            // call in the block's module takes its input as the expansion's tokens (bitflags'
            // `fn all() { .. $crate::__bitflags_expr_safe_attrs!(..) .. }`, written through
            // `__impl_bitflags!`'s argument). A body outside the text they place is no
            // expansion's: none. Materialized lazily on first nested call or inner body inside the
            // block so blocks with only items/impls allocate zero token streams in `home_bump` (rule 11).
            let moved_tokens: core::cell::OnceCell<Option<crate::nested_input::ExpansionTokens<'a>>> = core::cell::OnceCell::new();
            let make_moved_tokens = || {
                *moved_tokens.get_or_init(|| {
                    let of = body.tokens.or_else(|| deferred_tokens.map(render_tokens))?;
                    let at = crate::expansion_origins::offset_in(of.text, body.text)?;
                    let mut shifted: GuardedVec<'_, crate::crate_roots::Copied> = GuardedVec::with_capacity_in(copies.len(), scratch);
                    for c in copies.iter() {
                        shifted.push(crate::crate_roots::Copied { from: c.from.checked_add(at)?, ..*c });
                    }
                    Some(of.moved(text, &shifted, bump))
                })
            };
            let frag_tokens = if body.tokens.is_some() || deferred_tokens.is_some() {
                FragmentTokens::LazyOpt(&make_moved_tokens)
            } else {
                FragmentTokens::None
            };
            let mods = out.mods_made.as_slice();
            let place = Made { copies: file_start.map(|start| (start, copies.as_slice())), text, outline: &made.outline, at: Where::Expansion(body.loc), place: At::Expansion(call), dir: body.included_dir, written: body.written, marks, tokens: frag_tokens, synthetic_blocks: &synthetic_blocks };
            for m in mods.iter() {
                run.block_places.insert(shard_of_item_key(m.key), m.key, body.place);
            }
            let mut child_bodies: GuardedVec<'_, crate::task::BodySrc<'a>> = GuardedVec::new_in(scratch);
            make_modules(base, run, body.module, mods, place, body.depth, &mut child_bodies, scratch);
            run.record_sites(&child_bodies);
            let next_block_depth = block_depth.saturating_add(1);
            work.extend(child_bodies.iter().copied().map(|b| (b, next_block_depth, file_start.map(|_| body.loc.file))));
            // The outermost block's `mod` declaration: dropped, so the body's module binds nothing.
            out.decls = guard(DeclsBuilder::new(), alloc);
            add_lowered(run, call, At::Expansion(call), body.included_dir, out);
            run.expansions.insert(shard_of_item_key(call), call, Expansion::empty_with(Some(made)));
        };
        if let Some((par, _)) = parallel {
            crate::task::Scratch::run(&|work| par.call_scratch(work), Arena::of(bump), |s| commit(s.alloc()));
        } else {
            commit(scratch);
        }
    }
}

/// Drives an eager builtin's nested calls: `include!(concat!(env!("OUT_DIR"), "/x.rs"))`.
///
/// The rule, as the pinned library documents each builtin (core/src/macros/mod.rs): `include!`
/// takes "a string literal" path, `concat!` "any number of comma-separated literals",
/// `env!`'s argument is the variable's name; the compiler expands macro calls written in those
/// positions FIRST (the Reference's "Macros by example" has no eager form: these are compiler
/// builtins, and blaze-expand answers [`Expanded::NeedsExpanded`] listing them). Here they are
/// expanded inside-out by a worklist (no recursion), each answer sealed by its call's key, and
/// the outer builtin re-entered with them, at most [`EAGER_DEPTH`] calls deep. A nested call
/// must name a library builtin (`concat`, `core::concat`, `std::env`, ...) that the crate does not
/// shadow with a macro of its own: anything else is a typed refusal naming it ([`EagerRefusal`]).
/// The nested calls' reads (`env!`'s variable) are the crate's script outputs, already in its key.
struct EagerDriver<'s, 'a, 'w> {
    macro_name: &'a str,
    limit: usize,
    /// Where the builtins the nested calls name are defined.
    def_at: DefAt,
    shadowed: &'s dyn Fn(&str) -> bool,
    /// True for `format_args!` / `format_args_nl!` / `const_format_args!` expanded inside a block
    /// module: the template argument must expand to a string literal (0 items, 0 blocks) and is
    /// expanded with full macro resolution during body lowering (`blaze-zir` `ByName::call`), so
    /// a user `macro_rules!` in the template (`format_args!(csi!("{}"), { struct Local; 1 })`)
    /// stands in as `""` here while the trailing value arguments are still expanded for their
    /// block modules.
    opaque_template: bool,
    /// Where a note's text is kept: the crate's bump arena (a note outlives the call).
    keep: Bump<'a>,
    /// Where the work is done: the call's scratch ([`crate::task::Par::call_scratch`]), or the
    /// crate's allocator when the Par gave none.
    alloc: Alloc<'w>,
}

/// A nested call on the worklist: its builtin, its arguments, the calls nested in them once
/// it asked, and their answers so far.
struct EagerFrame<'a> {
    def: MacroDefinition<'a>,
    name: &'static str,
    input: TokenStream<'a>,
    site: CallSite,
    nested: Option<blaze_expand::GuardedVec<'a, NestedCall>>,
    answers: GuardedVec<'a, TokenStream<'a>>,
}

impl<'a, 'w> EagerDriver<'_, 'a, 'w> {
    fn refused(&self, nested: &str, why: EagerRefusal) -> ExpandNote<'a> {
        ExpandNote::Eager { macro_name: self.macro_name, nested: keep(nested, self.keep), why }
    }

    /// `call` of `def`, its nested calls expanded first when it is eager.
    fn expand(&self, def: Kept<'_>, call: &Call<'_>, cx: &impl ExpandCx) -> Result<blaze_expand::Expansion<'w>, ExpandNote<'a>> {
        let failed = |error| ExpandNote::Expand { macro_name: self.macro_name, error };
        let nested = match def.expand(call, cx, self.alloc).map_err(failed)? {
            Expanded::Expansion(expansion) => return Ok(expansion),
            Expanded::NeedsExpanded(nested) => nested,
        };
        // Only a function-like builtin is eager.
        let CallKind::FnLike { args } = call.kind else { return Err(self.refused(self.macro_name, EagerRefusal::NotACall)) };
        let answers = self.answers(args, &nested, call.site, cx)?;
        let mut refs: GuardedVec<'_, &TokenStream<'_>> = GuardedVec::with_capacity_in(answers.len(), self.alloc);
        refs.extend(answers.iter());
        let again = Call { kind: CallKind::FnLike { args }, site: call.site, eager: blaze_expand::Eager { inside: call.eager.inside, answers: &refs } };
        match def.expand(&again, cx, self.alloc).map_err(failed)? {
            Expanded::Expansion(expansion) => Ok(expansion),
            Expanded::NeedsExpanded(_) => Err(self.refused(self.macro_name, EagerRefusal::AskedAgain)),
        }
    }

    /// The answers of the outer call's `nested` calls, in order.
    fn answers(&self, outer: &TokenStream<'_>, nested: &[NestedCall], site: CallSite, cx: &impl ExpandCx) -> Result<GuardedVec<'w, TokenStream<'w>>, ExpandNote<'a>> {
        let alloc = self.alloc;
        let mut root: GuardedVec<'w, TokenStream<'w>> = GuardedVec::new_in(alloc);
        let mut stack: GuardedVec<'w, EagerFrame<'w>> = GuardedVec::new_in(alloc);
        loop {
            // The top frame, once its nested calls are answered (or before it asked): expanded.
            if let Some(top) = stack.last_mut().filter(|top| top.nested.as_ref().map_or(true, |n| top.answers.len() == n.len())) {
                let (key, result) = {
                    let mut refs: GuardedVec<'_, &TokenStream<'_>> = GuardedVec::with_capacity_in(top.answers.len(), alloc);
                    refs.extend(top.answers.iter());
                    let call = Call { kind: CallKind::FnLike { args: &top.input }, site: top.site, eager: blaze_expand::Eager { inside: Inside::EagerInput, answers: &refs } };
                    (call_key(&top.def, &call).0, expand(&top.def, &call, cx, alloc))
                };
                let name = top.name;
                match result.map_err(|error| ExpandNote::Expand { macro_name: self.macro_name, error })? {
                    Expanded::Expansion(expansion) => {
                        // The nested call failed (`env!` of a variable not set, ..): its own
                        // reason, as a failed call's (rustc reports the nested call's error).
                        // The note outlives the call: kept in the crate's allocator.
                        if let Some(failed) = blaze_expand::Failed::of(&expansion, self.keep) {
                            return Err(ExpandNote::Failed { path: keep(name, self.keep), implicit: false, failed });
                        }
                        let mut tokens = expansion.tokens;
                        tokens.seal(key);
                        stack.pop();
                        match stack.last_mut() {
                            Some(parent) => parent.answers.push(tokens),
                            None => root.push(tokens),
                        }
                    }
                    Expanded::NeedsExpanded(asked) if top.nested.is_none() => top.nested = Some(asked),
                    Expanded::NeedsExpanded(_) => return Err(self.refused(name, EagerRefusal::AskedAgain)),
                }
                continue;
            }
            // The next nested call of the top frame (or of the outer call): pushed.
            let (input, calls, done): (&TokenStream<'_>, &[NestedCall], usize) = match stack.last() {
                Some(top) => (&top.input, top.nested.as_deref().unwrap_or(&[]), top.answers.len()),
                None => (outer, nested, root.len()),
            };
            let Some(call) = calls.get(done) else { return Ok(root) };
            let path = with alloc = alloc { eager_path_text(input, call.path.start, call.path.end) }
                .ok_or_else(|| self.refused("", EagerRefusal::Stream))?;
            if call.kind != NestedKind::FnLike {
                return Err(self.refused(&path, EagerRefusal::NotACall));
            }
            if stack.len() >= self.limit {
                return Err(self.refused(&path, EagerRefusal::TooDeep));
            }
            let mut segments = path.split("::").filter(|s| !s.is_empty());
            let name = match (segments.next(), segments.next(), segments.next()) {
                (Some(name), None, None) | (Some("core" | "std"), Some(name), None) => Some(name),
                (None, _, _) | (Some(_), Some(_), _) | (Some(_), None, Some(_)) => None,
            };
            let which = name.and_then(BuiltinFn::of_library);
            let is_shadowed = which.is_some() && name.map_or(false, self.shadowed);
            let which = match (which, is_shadowed) {
                (Some(which), false) => which,
                (why_which, _) if self.opaque_template => {
                    let _ = why_which;
                    let mut empty = TokenStream::new_in(alloc);
                    let kind = TokenKind::Literal { kind: LitKind::Str, suffix_len: 0, spacing: Spacing::Alone };
                    if empty.push(kind, "", Ctx::root(site.edition)).is_err() {
                        return Err(self.refused(&path, EagerRefusal::Stream));
                    }
                    stack.clear();
                    root.push(empty);
                    continue;
                }
                (None, _) => return Err(self.refused(&path, EagerRefusal::NotBuiltin)),
                (Some(_), true) => return Err(self.refused(&path, EagerRefusal::Shadowed)),
            };
            let inner = call.inner();
            let Ok(mut args) = input.copy_in(u32_to_usize(inner.start)..u32_to_usize(inner.end), alloc) else {
                return Err(self.refused(&path, EagerRefusal::Stream));
            };
            let Some((path_start, path_end)) = usize::try_from(call.path.start).ok().zip(usize::try_from(call.path.end).ok()) else {
                return Err(self.refused(&path, EagerRefusal::Stream));
            };
            let Ok(child_site) = CallSite::from_path(input, path_start..path_end, &mut args, site.edition) else {
                return Err(self.refused(&path, EagerRefusal::Stream));
            };
            let def = MacroDefinition::builtin_fn(which, self.def_at, alloc);
            stack.push(EagerFrame { def, name: which.name(), input: args, site: child_site, nested: None, answers: GuardedVec::new_in(alloc) });
        }
    }
}

/// The path `stream`'s tokens `start..end` write, as source text (`a::b`).
fn eager_path_text<'a>(stream: &TokenStream<'_>, start: u32, end: u32) -> Option<GuardedString<'a>> using alloc: Alloc<'a> {
    let mut out = GuardedString::new_in(alloc);
    for token in stream.tokens().get(u32_to_usize(start)..u32_to_usize(end))? {
        match token.kind {
            TokenKind::Ident { .. } => out.push_str(stream.text_of(token)),
            TokenKind::Punct { .. } | TokenKind::Literal { .. } | TokenKind::Open(_) | TokenKind::Close(_) => out.push(':'),
        }
    }
    Some(out)
}

/// The one home of a macro's definition as blaze-expand takes it, from its lowered source:
/// `krate` and `edition` are the defining crate's (its `$crate`, its body's syntax), `shape`
/// how it is called (a builtin derive only as a derive). A proc macro's definition names its
/// crate by `runner`, the key its proc-macro runner knows it by ([`CrateNames::proc_key`]).
/// Every expansion, item-position here and in bodies ([`Names::macro_definition`]), builds its
/// definition here.
pub fn definition_of<'a>(
    mac: MacroSrc<'a>,
    krate: CrateItemKey,
    runner: Option<CrateItemKey>,
    edition: Edition,
    shape: CallShape,
    alloc: Alloc<'a>,
) -> Result<MacroDefinition<'a>, ExpandNote<'a>> {
    definition_of_in(mac, krate, runner, edition, shape, alloc)
}

pub(crate) fn definition_of_in<'m, 'd>(
    mac: MacroSrc<'m>,
    krate: CrateItemKey,
    runner: Option<CrateItemKey>,
    edition: Edition,
    shape: CallShape,
    alloc: Alloc<'d>,
) -> Result<MacroDefinition<'d>, ExpandNote<'m>> {
    let module = matches!(mac.body, MacroBody::Macro2 { .. }).then_some(mac.module);
    let def_at = DefAt {
        site: DefSite { krate, module },
        edition,
        export: if mac.export { Export::Exported } else { Export::Local },
        local_inner: if mac.local_inner { LocalInner::Yes } else { LocalInner::No },
        transparency: None,
    };
    let lexed = |text: &str, what: Lexed| lex(text, edition, alloc).map_err(|error| ExpandNote::Lex { macro_name: mac.name, what, error });
    Ok(match mac.body {
        MacroBody::Rules(body) => MacroDefinition::rules(lexed(body, Lexed::Body)?, def_at).with_dollar_crate(mac.dollar_crate),
        MacroBody::Macro2 { params, body } => {
            let params = match params {
                Some(p) => Some(lexed(p, Lexed::Parameters)?),
                None => None,
            };
            MacroDefinition::macro2(params, lexed(body, Lexed::Body)?, def_at).with_dollar_crate(mac.dollar_crate)
        }
        MacroBody::BuiltinFn(name) => match BuiltinFn::of_library(name) {
            Some(which) => MacroDefinition::builtin_fn(which, def_at, alloc),
            None => return Err(ExpandNote::BuiltinUnknown { name }),
        },
        MacroBody::BuiltinDerive { .. } if shape == CallShape::Derive => {
            match BuiltinDerive::ALL.into_iter().find(|it| it.name() == mac.name) {
                Some(which) => MacroDefinition::builtin_derive(which, def_at, alloc),
                None => return Err(ExpandNote::BuiltinUnknown { name: mac.name }),
            }
        }
        MacroBody::BuiltinDerive { .. } => return Err(ExpandNote::BuiltinOtherCalled { shape: CallShape::Derive, macro_name: mac.name }),
        // `#[global_allocator]` is the one built-in attribute blaze-expand writes (its four
        // allocator symbols beside the static); the rest stay refused by name.
        MacroBody::BuiltinOther(CallShape::Attr) if shape == CallShape::Attr && mac.name == BuiltinAttr::GlobalAllocator.name() => {
            MacroDefinition::builtin_attr(BuiltinAttr::GlobalAllocator, def_at, alloc)
        }
        MacroBody::BuiltinOther(shape) => return Err(ExpandNote::BuiltinOtherCalled { shape, macro_name: mac.name }),
        MacroBody::Proc { kind, helpers } => {
            // No runner holds its crate: the call has no definition here.
            let Some(runner) = runner else { return Err(ExpandNote::NoDefinition { shape, name: mac.name }) };
            let mut names: GuardedVec<'d, &str> = GuardedVec::new_in(alloc);
            names.extend(ProcAttr::helper_names(helpers));
            let at = DefAt { site: DefSite { krate: runner, module: None }, ..def_at };
            MacroDefinition::proc_macro(runner, kind, mac.name, &names, at, alloc)
                .map_err(|error| ExpandNote::Expand { macro_name: mac.name, error: ExpandError::Stream { stream: None, error } })?
        }
    })
}

/// Why [`Names::macro_definition`] has no definition for a path.
#[derive(Clone, Copy, Debug)]
pub enum MacroDefError<'a> {
    /// The path names nothing usable ([`Names::item_at`]'s error).
    Path(PathError),
    /// It names a macro with no lowered source: a procedural one (its crate's proc-macro
    /// runner's) or one not read.
    NoSource { def: Def, krate: usize },
    /// The source does not make a definition (it does not lex, a builtin with no form).
    Refused(ExpandNote<'a>),
}

/// The planted bug's match ([`AttrPlant::Spelling`]): two paths' texts, spaces taken out. A
/// `$crate` an expansion wrote is `$crate` on the item and `crate` in the lowering's text, so
/// this never finds it.
fn same_spelling(a: &str, b: &str) -> bool {
    a.chars().filter(|c| !c.is_whitespace()).eq(b.chars().filter(|c| !c.is_whitespace()))
}

/// A fragment's tables added to the run's.
fn add_lowered<'a, 's>(run: &Run<'a, '_, '_>, owner: ItemKey, at: At, dir: Option<&'a str>, out: Lowered<'a, 'a, 's>) {
    if !out.macros.is_empty() && run.shadowed_init.0.load(Ordering::Acquire) {
        let mut shadowed = run.shadowed_macros.0.write();
        if shadowed.initialized {
            for (_, m) in out.macros.iter() {
                if !matches!(m.body, MacroBody::BuiltinFn(b) if b == m.name) {
                    shadowed.insert_sorted(m.name);
                }
            }
        }
    }
    let notes = run.tables.add(owner, at, dir, out);
    run.extend_notes(notes.into_iter().map(NamesNote::Lower));
}

/// The text a fragment that writes modules is: its text and outline, the lowering's `Where`
/// and the place its items are given.
#[derive(Clone, Copy)]
struct Made<'c, 'a> {
    text: &'a str,
    outline: &'a Outline<'a>,
    at: Where,
    place: At,
    /// The folder of the file an `include!` read this fragment from ([`crate::included`]):
    /// where a `mod x;` written at the fragment's top is found and what its `#[path]` is
    /// relative to. Calls inherit it until a nested include or module establishes its own.
    dir: Option<&'a str>,
    /// [`Fragment::written`] of this text: what an inline module made from it is written in.
    written: &'a str,
    /// Physical base and body-relative ranges, sorted by output offset.
    copies: Option<(u32, &'c [crate::crate_roots::Copied])>,
    /// [`Fragment::marks`] of this text.
    marks: Option<crate::crate_roots::TextMarks<'a>>,
    /// [`Fragment::tokens`] of this text (kept lazy until an inline module lowers a nested call).
    tokens: FragmentTokens<'c, 'a>,
    /// Sorted byte offsets in `text` of synthetic block module names written by
    /// `expanded_blocks::render` (`make_blocks` / `statements_as_items`). Empty for all real
    /// source files and ordinary macro expansions, so a user or macro module legitimately named
    /// `__blaze_block_*` is never mistaken for a synthetic block.
    synthetic_blocks: &'c [u32],
}

fn containing_dir(path: &str) -> &str {
    match path.rsplit_once('/') {
        Some(("", _)) => "/",
        Some((dir, _)) => dir,
        None => "",
    }
}

/// Borrow paths and the inherited block context without copying ancestors.
fn place_of<'r, 'a: 'r, S>(
    base: &Base<'r, 'a, S>,
    run: &Run<'a, '_, '_>,
    module: ItemKey,
) -> Option<(&'r str, &'r str, bool, &'r str)> {
    if let Some(&i) = base.tree.by_key.get(&module) {
        let m = base.tree.modules.get(i)?;
        return Some((m.dir.as_str(), m.path_dir.as_str(), false, m.path.as_str()));
    }
    if let Some(it) = base.made_before.and_then(|m| m.get(&module)) {
        return Some((it.dir, it.path_dir, it.in_body, it.path));
    }
    run.made.get_with(shard_of_item_key(module), &module, |it| {
        (it.dir, it.path_dir, it.in_body, it.path)
    })
}

/// The file at `path`, read and outlined the first time a module names it.
fn file_at<'a, S: SourceTexts<'a>>(base: &Base<'_, 'a, S>, run: &Run<'a, '_, '_>, path: &str) -> Option<(u32, &'a SourceFile<'a>)> {
    register_file(base, run, path, FileUse::Module, || base.sources.read(base.index, path))
}

/// Module discovery and token includes publish into the same append-only file table.
fn register_file<'a, S>(base: &Base<'_, 'a, S>, run: &Run<'a, '_, '_>, path: &str, usage: FileUse, read: impl FnOnce() -> Option<&'a str>) -> Option<(u32, &'a SourceFile<'a>)> {
    run.files.get_or_add(path, usage, || {
        let text = read()?;
        let path = keep(path, base.bump);
        let file_defaults = edition::default_extensions_for_path(path, base.defaults);
        Some(file_of(
            path,
            text,
            blaze_zir::file_items::outline_with_defaults(text, base.edition, blaze_zir::Bodies::Skipped, file_defaults, base.alloc),
            base.shown_from,
            base.bump,
        ))
    })
}

/// Makes the modules `mods`, written in a fragment of `parent` (`made`), and every module
/// inside them: each one's declarations lowered from its own items (an inline one's from its
/// body, a `mod x;` one's from its file, found as the walk finds one), its place recorded in
/// `run.made`. The worklist queues each nested module after recording its parent.
fn make_modules<'c, 'a, S: SourceTexts<'a>>(
    base: &Base<'_, 'a, S>,
    run: &Run<'a, '_, '_>,
    parent: ItemKey,
    mods: &[ModMade<'a>],
    made: Made<'c, 'a>,
    depth: u32,
    // The bodies lowered in the made modules that may write an impl in a block, added.
    bodies: &mut impl Extend<crate::task::BodySrc<'a>>,
    scratch: Alloc<'_>,
) {
    let alloc = base.alloc;
    let bump = base.bump;
    let top = parent;
    let mut work: GuardedVec<'_, (ItemKey, ModMade<'a>, Made<'c, 'a>, usize)> = GuardedVec::with_capacity_in(mods.len(), scratch);
    work.extend(mods.iter().map(|m| (parent, *m, made, 0)));
    while let Some((parent, m, made, module_depth)) = work.pop() {
        let note = |note: MadeNote<'a>| run.note(NamesNote::Made { name: m.name, at: m.loc, note });
        if run.made.contains_key(shard_of_item_key(m.key), &m.key) {
            continue;
        }
        if module_depth >= crate::MAX_MODULE_DEPTH || run.made.len() >= MAX_MADE_MODULES {
            note(MadeNote::TooMany);
            continue;
        }
        let Some((dir, path_dir, in_body, parent_path)) = place_of(base, run, parent) else {
            note(MadeNote::NoPlace);
            continue;
        };
        // A module written at the top of an included file ([`crate::included`]): the included
        // file's folder is its parent's folder. One inside an inline module of that file has
        // that module as its parent, whose folder was made from this one.
        let (dir, path_dir) = match made.dir {
            Some(included) if parent == top => (included, included),
            Some(_) | None => (dir, path_dir),
        };
        let (fragment_of, item, mdir, mpdir): (Made<'c, 'a>, Option<ItemIndex>, &'a str, &'a str) = if m.inline {
            // A synthetic block module emitted by `expanded_blocks::render` is an anonymous scope,
            // never a folder segment: rustc (`DirectoryOwnership::UnownedViaBlock`) resolves both
            // `#[path]` and nested inline modules inside a block against the enclosing module's
            // `path_dir`. Identified structurally by its rendered name offset rather than by name
            // prefix so a genuine user/macro `mod __blaze_block_*` keeps its own folder segment.
            // For any real inline module, `#[path]` resolves against `path_dir` and a bare `mod m`
            // against `dir`, matching `walk` (`task/lower.rs`).
            let d = if m.origin.is_block() {
                keep(path_dir, bump)
            } else {
                let d = match m.path_attr {
                    Some(p) => joined(path_dir, &[p], scratch),
                    None => joined(dir, &[m.name], scratch),
                };
                keep(&d, bump)
            };
            (made, Some(m.item), d, d)
        } else {
            let sub = keep(&joined(dir, &[m.name], scratch), bump);
            let (file, mdir, mpdir) = if let Some(p) = m.path_attr {
                let target = joined(path_dir, &[p], scratch);
                let parent_dir = keep(containing_dir(&target), bump);
                let Some(file) = file_at(base, run, &target) else {
                    note(MadeNote::FileNotFound { path: keep(&target, bump) });
                    continue;
                };
                (file, parent_dir, parent_dir)
            } else {
                let mut bl_name = GuardedString::new_in(scratch);
                bl_name.push_str(m.name);
                bl_name.push_str(".bl");
                let mut rs_name = GuardedString::new_in(scratch);
                rs_name.push_str(m.name);
                rs_name.push_str(".rs");
                let a_bl = joined(dir, &[&*bl_name], scratch);
                let a_rs = joined(dir, &[&*rs_name], scratch);
                let b_bl = joined(dir, &[m.name, "mod.bl"], scratch);
                let b_rs = joined(dir, &[m.name, "mod.rs"], scratch);
                let f_a_bl = file_at(base, run, &a_bl);
                let f_a_rs = file_at(base, run, &a_rs);
                let f_b_bl = file_at(base, run, &b_bl);
                let f_b_rs = file_at(base, run, &b_rs);
                match (f_a_bl, f_a_rs, f_b_bl, f_b_rs) {
                    (Some(_), Some(_), _, _) => {
                        note(MadeNote::AmbiguousFiles { first: keep(&a_bl, bump), second: keep(&a_rs, bump) });
                        continue;
                    }
                    (_, _, Some(_), Some(_)) => {
                        note(MadeNote::AmbiguousFiles { first: keep(&b_bl, bump), second: keep(&b_rs, bump) });
                        continue;
                    }
                    (Some(_), None, Some(_), None) => {
                        note(MadeNote::AmbiguousFiles { first: keep(&a_bl, bump), second: keep(&b_bl, bump) });
                        continue;
                    }
                    (Some(_), None, None, Some(_)) => {
                        note(MadeNote::AmbiguousFiles { first: keep(&a_bl, bump), second: keep(&b_rs, bump) });
                        continue;
                    }
                    (None, Some(_), Some(_), None) => {
                        note(MadeNote::AmbiguousFiles { first: keep(&a_rs, bump), second: keep(&b_bl, bump) });
                        continue;
                    }
                    (None, Some(file), None, Some(_)) => {
                        // As in the source walk, diagnose both Rust files and take x.rs.
                        match base.both_files {
                            Some(locations) => locations.lock().push(m.loc),
                            None => note(MadeNote::AmbiguousFiles { first: keep(&a_rs, bump), second: keep(&b_rs, bump) }),
                        }
                        (file, sub, keep(dir, bump))
                    }
                    (Some(file), None, None, None) | (None, Some(file), None, None) => (file, sub, keep(dir, bump)),
                    (None, None, Some(file), None) | (None, None, None, Some(file)) => (file, sub, sub),
                    (None, None, None, None) => {
                        note(MadeNote::FileNotFound { path: keep(&b_rs, bump) });
                        continue;
                    }
                }
            };
            let (at, file) = file;
            if !file_attrs(base.cfg, &file.outline, file.text, scratch).cfg_ok {
                note(MadeNote::CfgOff);
                continue;
            }
            (Made { copies: None, text: file.text, outline: &file.outline, at: Where::File(at), place: At::File(at), dir: None, written: file.path, marks: None, tokens: FragmentTokens::None, synthetic_blocks: &[] }, None, mdir, mpdir)
        };
        let fragment = Fragment {
            synthetic_blocks: fragment_of.synthetic_blocks,
            module: m.key,
            owner: m.key,
            text: fragment_of.text,
            outline: fragment_of.outline,
            items: item,
            at: fragment_of.at,
            depth,
            made: true,
            members_of: None,
            written: fragment_of.written,
            kept: None,
            marks: fragment_of.marks,
            tokens: fragment_of.tokens,
        };
        let mut out = crate::task::lower_with_copies(
            LowerCx {
                krate: base.key, tools: &base.root.tools, edition: base.edition, cfg: base.cfg, walked: base.tree,
                procs: base.expansion_procs(), entry: false, harness: false, order: base.sources.attr_order(),
            },
            fragment, fragment_of.copies, scratch, scratch, bump,
        );
        bodies.extend(out.bodies.iter().copied());
        let mut path = GuardedString::with_capacity_in(parent_path.len() + 2 + m.name.len(), scratch);
        path.push_str(parent_path);
        path.push_str("::");
        path.push_str(m.name);
        let module = MadeModule {
            origin: m.origin,
            info: ModuleInfo { krate: base.key, parent: Some(parent), name: Some(m.name), no_implicit_prelude: m.no_implicit_prelude },
            decls: core::mem::replace(&mut out.decls, guard(DeclsBuilder::new(), alloc)),
            in_body: in_body || m.origin.is_block(),
            path: keep(&path, bump),
            dir: mdir,
            path_dir: mpdir,
            at: fragment_of.place,
            item,
        };
        let m_shard = shard_of_item_key(m.key);
        run.made.insert(m_shard, m.key, module);
        run.made_keys.lock().push(m.key);
        for inner in out.mods_made.iter() {
            work.push((m.key, *inner, fragment_of, module_depth + 1));
        }
        add_lowered(run, m.key, fragment_of.place, None, out);
    }
}

/// Shared read-only view of an immutable [`CrateNames`] across concurrent section-encoding workers.
/// Constructible only after resolution finishes via [`CrateNames::frozen`].
pub struct FrozenCrateNames<'a>(&'a CrateNames<'a>);

impl<'a> FrozenCrateNames<'a> {
    /// Encode the names section into the worker's arena. Only the output
    /// borrows the arena. No source collection or allocator leaves the encoder.
    #[inline]
    pub fn encode_names<'b>(&self, arena: Arena<'b>) -> Result<blaze_surface::RecordBytes<'b>, crate::names_record::NamesRecordError> {
        crate::names_record::encode(arena, self.0)
    }

    /// Encode the items section with worker-local storage. The driver only
    /// receives the encoder's Send tasks, never the full crate.
    #[cfg(feature = "records")]
    #[inline]
    pub fn encode_items<'b>(
        &self,
        include_grain: bool,
        par: &impl crate::items_record::ItemsPar,
        alloc: Alloc<'b>,
    ) -> Result<blaze_surface::RecordBytes<'b>, crate::items_record::ItemsRecordError> {
        crate::items_record::encode_for_par(self.0, include_grain, par, alloc)
    }
}

impl Copy for FrozenCrateNames<'_> {}

impl Clone for FrozenCrateNames<'_> {
    fn clone(&self) -> Self {
        *self
    }
}

// SAFETY: copies may encode the same crate concurrently. The private borrow
// keeps the solved tables and backing storage alive. Both encoders only read
// map entries, slices and immutable values: scopes, chains, enums and refusal
// data for names, plus module/item tables, cfg atoms, text, outlines and
// origins for items. Neither path updates a source cache, clones an owning
// collection or invokes its allocator. Scratch (including macro effects) and
// output use the supplied destination. ItemsPar sees only Send tasks and a
// Sync callback. Neither results nor errors expose a source handle. Keep the
// borrow private: even a shared CrateNames would allow source-frame allocation.
#[cfg(all(feature = "parallel", feature = "records"))]
unsafe impl Send for FrozenCrateNames<'_> {}

impl<'a> CrateNames<'a> {
    /// Borrow the tables for the CLI's section encoders.
    #[inline]
    pub fn frozen(&self) -> FrozenCrateNames<'_> {
        FrozenCrateNames(self)
    }
}

#[cfg(feature = "parallel")]
struct SharedPreparesInner<B: blaze_own::Headed + blaze_own::BumpAlloc + Send + Sync + 'static> {
    // Fields drop in declaration order. No raw cache pointer or manual drop.
    prepares: Prepares<'static>,
    _bump: blaze_own::Box<B, blaze_own::SharedAlloc<'static>>,
}

// SAFETY: the Box keeps B at a stable address. All owned cache columns
// are allocated by that Send + Sync B, including copies of foreign inputs.
// Moving the owner transfers both fields together and their one drop.
#[cfg(feature = "parallel")]
unsafe impl<B: blaze_own::Headed + blaze_own::BumpAlloc + Send + Sync + 'static> Send for SharedPreparesInner<B> {}
// SAFETY: all map mutations use shard locks. Published definitions are
// immutable and use only B. Accessors borrow the cache, hence a live Arc.
#[cfg(feature = "parallel")]
unsafe impl<B: blaze_own::Headed + blaze_own::BumpAlloc + Send + Sync + 'static> Sync for SharedPreparesInner<B> {}

/// Stage-scoped compiled declarative macro cache (`Prepares`), shared across all crates in one
/// `Names` stage so `core`/`std`/`serde`/`cfg_if!` macros are lexed and compiled once per build
/// and freed cleanly when the stage finishes (rule 70).
#[cfg(feature = "parallel")]
pub struct SharedPrepares<B: blaze_own::Headed + blaze_own::BumpAlloc + Send + Sync + 'static>(
    blaze_own::Arc<SharedPreparesInner<B>, blaze_own::SharedAlloc<'static>>,
);

#[cfg(feature = "parallel")]
impl<B: blaze_own::Headed + blaze_own::BumpAlloc + Send + Sync + 'static> SharedPrepares<B> {
    pub fn new(bump: B, kept: blaze_own::SharedAlloc<'static>) -> Self {
        let bump = blaze_own::Box::new_in(bump, kept);
        // SAFETY: this private Box is never mutably borrowed or moved out.
        // Its pointee stays fixed until after the cache drops, including on
        // unwind. All accessors shorten erased handles to the Arc borrow.
        let bump_ref: &'static B = unsafe { &*blaze_own::Box::as_ptr(&bump) };
        let prepares = Prepares::empty(Bump::of(bump_ref));
        Self(blaze_own::Arc::new_in(SharedPreparesInner { prepares, _bump: bump }, kept))
    }

    pub fn share(&self) -> Self {
        Self(blaze_own::Share::share(&self.0))
    }

    /// Stage-local cache. The erased arena lifetime is internal to the stage.
    /// Allocators and compiled definitions borrow this reference, never the erased lifetime.
    pub fn prepares(&self) -> &Prepares<'static> {
        &self.0.prepares
    }
}

/// Completion of a map using the driver's borrowed slot ABI. Par::map
/// admits thread-local captures and results. Evaluate those on the caller
/// before dispatch, and let any helper publish the completed prefix. No
/// worker ever receives a closure, a slot pointer or a result.
#[cfg(feature = "parallel")]
pub struct ParMapWork<'a, F, T> {
    next: &'a core::sync::atomic::AtomicUsize,
    completed: usize,
    signature: core::marker::PhantomData<fn(&F) -> T>,
}

#[cfg(feature = "parallel")]
impl<F, T> Copy for ParMapWork<'_, F, T> {}

#[cfg(feature = "parallel")]
impl<F, T> Clone for ParMapWork<'_, F, T> {
    fn clone(&self) -> Self {
        *self
    }
}

#[cfg(feature = "parallel")]
impl<'a, F: Fn(usize) -> T, T> ParMapWork<'a, F, T> {
    pub fn new(
        f: &F,
        slots: &[core::cell::UnsafeCell<Option<T>>],
        next: &'a core::sync::atomic::AtomicUsize,
        stride: usize,
    ) -> Self {
        // Never use a caller-writable cursor as an ownership proof. A fresh
        // iterator owns the visit order even across nested maps or resets.
        for (idx, slot) in slots.chunks(stride.max(1)).flatten().enumerate() {
            let value = f(idx);
            // SAFETY: UnsafeCell is !Sync. We never send this borrow or
            // expose a reference into the cell. The slot holds a valid Option
            // throughout safe callbacks. Replace has no user code, and ends
            // before dropping the old value (which can re-enter or panic).
            let old = unsafe { slot.get().replace(Some(value)) };
            drop(old);
        }
        Self { next, completed: slots.len(), signature: core::marker::PhantomData }
    }

    pub fn drain(self) {
        self.next.fetch_max(self.completed, core::sync::atomic::Ordering::Release);
    }
}

#[cfg(test)]
#[test]
fn file_place_tracks_the_included_file_across_git_packages() -> Result<(), blaze_expand::seen::RepoDirError<'static>> {
    use crate::crate_env::{BinNames, CrateEnv, EnvFacts};
    use blaze_expand::seen::SeenRoot;

    let frame = crate::tests::SyncFrame::new();
    let bump = frame.bump();
    let package = "/7/crates/pkg/";
    let facts = EnvFacts {
        crate_name: "pkg",
        package: Some(("pkg", "1.0.0")),
        bin: None,
        seen: SeenRoot::git("crates/pkg")?,
        read_folder: package,
        build_script: false,
        #[cfg(feature = "build-script")]
        script: None,
        test_or_bench: false,
        bin_exes: BinNames::NONE,
        meta: None,
    };
    let env = match CrateEnv::of(facts, bump.alloc()) {
        Ok(env) => env,
        Err(error) => panic!("invalid crate environment for included file: {error}"),
    };
    for (path, expected) in [
        ("/7/crates/pkg/src/sub/a.rs", "pkg-1.0.0/src/sub/a.rs"),
        ("/7/crates/other/deep/d.rs", "pkg-1.0.0/../other/deep/d.rs"),
    ] {
        let source = file_of(path, "", outline("", Edition::E2021, bump.alloc()), package, bump);
        let file = ExpansionFile::new(source, 0);
        let cache = core::cell::OnceCell::new();
        assert_eq!(file.place(PlaceOf::File, None, Some(&env), &cache, bump), Ok(HostPlace::Text(expected)));
    }
    Ok(())
}

#[cfg(all(test, feature = "parallel", feature = "records"))]
pub(crate) mod parallel_determinism_tests {
    use super::*;
    use crate::crate_scope::resolve_crate_verified_with;
    use crate::surface::BlockScopes;
    use crate::task::{NamesPart, Serial, Stage};
    use blaze_mem::{Frame, Root, RootOpts, SharedBump, Tag};
    use blaze_own::Erased;
    use blaze_unit_graph::{Implicit, Prelude, StdIs};
    use core::cell::UnsafeCell;
    use core::sync::atomic::{AtomicUsize, Ordering};

    #[test]
    fn map_cursor_stops_at_the_last_slot_even_with_a_maximal_stride() {
        let slots = [UnsafeCell::new(None), UnsafeCell::new(None)];
        let next = AtomicUsize::new(0);
        let work = ParMapWork::new(&|i| i, &slots, &next, usize::MAX);
        work.drain();
        work.drain();
        assert_eq!(next.load(Ordering::Relaxed), slots.len());
        assert_eq!(slots.map(UnsafeCell::into_inner), [Some(0), Some(1)]);
    }

    #[test]
    fn map_keeps_local_values_on_the_caller_and_ignores_cursor_resets() {
        let local = std::rc::Rc::new(core::cell::Cell::new(0));
        let slots = [UnsafeCell::new(None), UnsafeCell::new(None)];
        let next = AtomicUsize::new(usize::MAX);
        let work = ParMapWork::new(&|_| {
            local.set(local.get() + 1);
            next.store(0, Ordering::Relaxed);
            local.clone()
        }, &slots, &next, 0);
        std::thread::scope(|scope| {
            scope.spawn(move || work.drain());
            work.drain();
        });
        assert_eq!(local.get(), 2);
        assert_eq!(next.load(Ordering::Acquire), 2);
        drop(slots);
        assert_eq!(std::rc::Rc::strong_count(&local), 1);
    }

    #[test]
    fn map_panic_leaves_initialized_slots_for_the_owner() {
        let local = std::rc::Rc::new(());
        let slots = [UnsafeCell::new(Some(local.clone())), UnsafeCell::new(None)];
        let next = AtomicUsize::new(0);
        let failed = std::panic::catch_unwind(core::panic::AssertUnwindSafe(|| {
            ParMapWork::new(&|i| {
                assert_eq!(i, 0);
                local.clone()
            }, &slots, &next, 1)
        }));
        assert!(failed.is_err());
        assert_eq!(next.load(Ordering::Relaxed), 0);
        drop(slots);
        assert_eq!(std::rc::Rc::strong_count(&local), 1);
    }

    fn stage_index(stage: Stage) -> usize {
        Stage::ALL.iter().position(|&s| s == stage).expect("stage in Stage::ALL")
    }

    fn part_index(part: NamesPart) -> usize {
        match part {
            NamesPart::Walk => 0,
            NamesPart::Outline => 1,
            NamesPart::TreeAgain => 2,
            NamesPart::Blocks => 3,
            NamesPart::Load => 4,
            NamesPart::Outside => 5,
            NamesPart::Run => 6,
            NamesPart::Scopes => 7,
            NamesPart::Groups => 8,
            NamesPart::Records => 9,
        }
    }

    pub(crate) struct ThreadPar {
        workers: usize,
        scopes: BlockScopes,
        reverse: bool,
        in_map: AtomicUsize,
        map_calls: AtomicUsize,
        stage: AtomicUsize,
        part: AtomicUsize,
        mapped_stages: AtomicUsize,
        mapped_parts: AtomicUsize,
        par_waves: AtomicUsize,
        two_call_waves: AtomicUsize,
    }

    impl ThreadPar {
        pub(crate) fn new(workers: usize) -> Self {
            Self {
                workers,
                scopes: BlockScopes::Modules,
                reverse: false,
                in_map: AtomicUsize::new(0),
                map_calls: AtomicUsize::new(0),
                stage: AtomicUsize::new(stage_index(Stage::Try)),
                part: AtomicUsize::new(part_index(NamesPart::Walk)),
                mapped_stages: AtomicUsize::new(0),
                mapped_parts: AtomicUsize::new(0),
                par_waves: AtomicUsize::new(0),
                two_call_waves: AtomicUsize::new(0),
            }
        }
    }

    impl Par for ThreadPar {
        fn block_scopes(&self) -> BlockScopes {
            self.scopes
        }

        fn names_part(&self, part: NamesPart) {
            self.part.store(part_index(part), Ordering::Relaxed);
        }

        fn stage(&self, stage: crate::task::Stage) {
            self.stage.store(stage_index(stage), Ordering::Relaxed);
        }

        fn map<T, F: Fn(usize) -> T>(&self, n: usize, f: F, out: &mut GuardedVec<'_, T>) {
            if self.workers <= 1 || n < 2 {
                for i in 0..n {
                    out.push(f(i));
                }
                return;
            }
            self.map_calls.fetch_add(1, Ordering::Relaxed);
            let stage = self.stage.load(Ordering::Relaxed);
            self.mapped_stages.fetch_or(1 << stage, Ordering::Relaxed);
            if stage == stage_index(Stage::Solve) {
                self.mapped_parts.fetch_or(1 << self.part.load(Ordering::Relaxed), Ordering::Relaxed);
            }
            if stage == stage_index(Stage::Expand) {
                self.par_waves.fetch_add(1, Ordering::Relaxed);
                if n == 2 {
                    self.two_call_waves.fetch_add(1, Ordering::Relaxed);
                }
            }
            if self.reverse {
                let start = out.len();
                out.extend((0..n).rev().map(f));
                out[start..].reverse();
                return;
            }
            let slot_root = Root::new(RootOpts::TEST_ARENA).expect("slot root");
            let mut slots = GuardedVec::from_iter_in((0..n).map(|_| UnsafeCell::new(None::<T>)), slot_root.alloc());
            let next = AtomicUsize::new(0);
            self.in_map.fetch_add(1, Ordering::AcqRel);
            let work = ParMapWork::new(&f, &slots, &next, 1);
            work.drain();
            assert_eq!(next.load(Ordering::Acquire), n);
            self.in_map.fetch_sub(1, Ordering::Release);
            out.reserve(n);
            for slot in slots.iter_mut() {
                out.push(slot.get_mut().take().expect("map left an empty slot"));
            }
        }

        fn call_scratch(&self, work: &mut dyn FnMut(Arena<'_>)) -> crate::task::Scratch {
            if self.in_map.load(Ordering::Acquire) > 0 {
                let local = Frame::with_reserve(32 << 20, Tag::Expand).expect("worker scratch");
                let erased = Erased::new(&local);
                work(erased.arena());
                return crate::task::Scratch::Reset;
            }
            crate::task::Scratch::Kept
        }
    }

    struct FixtureSources<'a>(&'a [(&'a str, &'a str)]);

    impl<'a> SourceTexts<'a> for FixtureSources<'a> {
        fn read(&self, _krate: usize, path: &str) -> Option<&'a str> {
            self.0.iter().find(|(p, _)| *p == path).map(|(_, t)| *t)
        }
    }

    #[test]
    fn parallel_macro_waves_keep_the_same_cold_and_warm_records() {
        use blaze_ids::producer::{Expander, Producers};

        const BUILTINS: &str = "
#![no_core]
#![feature(no_core, rustc_attrs, decl_macro)]
#[rustc_builtin_macro]
pub macro Debug($item:item) {}
#[rustc_builtin_macro]
pub macro Clone($item:item) {}
#[rustc_builtin_macro]
pub macro PartialEq($item:item) {}
#[rustc_builtin_macro]
pub macro global_allocator($item:item) {}
";
        const MIXED: &str = "
#[derive(Debug, Clone, PartialEq)]
pub struct Triple { #[cfg(on)] a: u8, b: u8 }
#[macro_export]
macro_rules! exported { () => { pub struct Exported; }; }
mod local {
    macro_rules! make { ($name:ident) => { pub struct $name; }; }
    make!(Local);
    make!(Other);
}
exported!();
#[global_allocator]
static ALLOC: Triple = Triple { a: 1, b: 2 };
";
        const TWO: &str = "#[derive(Debug, Clone)] pub struct Pair(u8);";
        let holder = Root::new(RootOpts::TEST_ARENA).expect("record arena");
        let holder_alloc = holder.alloc();
        let producer = Producers::for_tests(b"parallel kept waves").get::<Expander>();

        for (fixture, expected_keys) in [(MIXED, 6), (TWO, 2)] {
            let mut source = GuardedString::new_in(holder_alloc);
            source.push_str(BUILTINS);
            source.push_str(fixture);
            let files = [("/pkg/src/lib.rs", source.as_str())];
            let sources = FixtureSources(&files);
            let input = CrateInput {
                name: "parallel_kept",
                key: CrateItemKey(ContentId::of("parallel kept waves", b"crate")),
                edition: Edition::E2021,
                implicit: Implicit { std: StdIs::Rust, prelude: Prelude::Rust(edition::Edition::Edition2021), proc_macro: false, entry: false },
                root: files[0].0,
                shown_from: "/pkg",
                features: &[],
                deps: &[],
                cfg: &[("on", None)],
                #[cfg(feature = "build-script")]
                script: None,
            };
            let solve = |workers, earlier: Option<&[u8]>| {
                let frame = Frame::new(Tag::Nameres).expect("names frame");
                let erased = Erased::new(&frame);
                let bump = erased.bump();
                let alloc = bump.alloc();
                let shared = SharedBump::new(128 << 20, Tag::Nameres).expect("shared arena");
                let parallel_bump = Bump::of(&shared);
                let prepares = Prepares::new_in(if workers > 1 { parallel_bump } else { bump });
                let kept = crate::expansions::KeptExpansions::open(producer, earlier.map(|bytes| aligned(bytes, bump)), alloc).expect("kept set");
                let graph = graph_of(core::slice::from_ref(&input), Sysroot::default(), alloc).expect("graph");
                let by_prefix = HashMap::new_in(alloc);
                let built = Built { crates: &[None], by_prefix: &by_prefix, asked: None };
                let par = ThreadPar::new(workers);
                let names = resolve_one_with(
                    &graph, &input, CrateId(0), 0, &built, &sources, &par, prepares, &kept,
                    ResolveOpts { write_inner: false, parallel_bump: (workers > 1).then_some(parallel_bump), par_workers: workers },
                    bump,
                ).expect("resolve");
                if workers > 1 {
                    assert!(par.par_waves.load(Ordering::Relaxed) > 0, "an expansion wave must run through the batched map");
                    if fixture == TWO {
                        assert!(par.two_call_waves.load(Ordering::Relaxed) > 0, "the two derives must run in a single batch");
                    }
                }
                // Compare the worker-facing API with the direct serial encoders
                // on both cold and reused expansions below.
                let (names_bytes, items_bytes) = if workers > 1 {
                    let frozen = names.frozen();
                    let expected_names = crate::names_record::encode(Arena::of(bump), &names).expect("names record");
                    let expected_items = crate::items_record::encode(&names, alloc).expect("items record");
                    // Send two copies of the same borrow. Only byte slices cross
                    // with them, each worker owns its destination frame.
                    let want_names: &[u8] = &expected_names;
                    let want_items: &[u8] = &expected_items;
                    std::thread::scope(|scope| {
                        scope.spawn(move || {
                            let local = Frame::new(Tag::Nameres).expect("names worker");
                            let erased = Erased::new(&local);
                            let bytes = frozen.encode_names(erased.arena()).expect("frozen names record");
                            assert_eq!(&bytes[..], want_names);
                        });
                        scope.spawn(move || {
                            let local = Frame::new(Tag::Nameres).expect("items worker");
                            let erased = Erased::new(&local);
                            let bytes = frozen.encode_items(true, &crate::items_record::SerialItemsPar, erased.bump().alloc())
                                .expect("frozen items record");
                            assert_eq!(&bytes[..], want_items);
                        });
                    });
                    (expected_names, expected_items)
                } else {
                    (
                        crate::names_record::encode(Arena::of(bump), &names).expect("names record"),
                        crate::items_record::encode(&names, alloc).expect("items record"),
                    )
                };
                let kept_bytes = kept.record(alloc).expect("kept record");
                if fixture == MIXED {
                    assert!(names.expansions.iter().any(|(_, expansion)| {
                        expansion.made.map_or(false, |made| made.text.contains("__rust_alloc"))
                    }), "the attribute macro must expand");
                }
                (
                    GuardedVec::from_slice_in(&names_bytes, holder_alloc),
                    GuardedVec::from_slice_in(&items_bytes, holder_alloc),
                    GuardedVec::from_slice_in(&kept_bytes, holder_alloc),
                    kept.counts(),
                )
            };
            let cold = solve(1, None);
            assert_eq!(cold.3.made, expected_keys);
            assert_eq!(solve(4, None), cold);
            let warm = solve(1, Some(&cold.2));
            assert_eq!(warm.3.found, expected_keys);
            assert_eq!(warm.3.made, 0);
            assert_eq!(solve(4, Some(&cold.2)), warm);
            assert_eq!((&warm.0, &warm.1, &warm.2), (&cold.0, &cold.1, &cold.2));
        }
    }

    #[test]
    fn parallel_lower_modules_scopes_and_macro_waves_match_serial_byte_for_byte() {
        let holder_root = Root::new(RootOpts::TEST_ARENA).expect("fixture holder root");
        let h_alloc = holder_root.alloc();
        let fixture_frame = Frame::new(Tag::Nameres).expect("fixture frame");
        let fixture_erased = Erased::new(&fixture_frame);
        let fixture_bump = fixture_erased.bump();

        // Twenty files cross every parallel threshold. A single expansion also
        // yields enough nested bodies for a wave with deferred token streams.
        let mut file_entries = GuardedVec::new_in(h_alloc);
        let mut root_src = GuardedString::from_str_in(
            "#![no_core]\n\
            #[rustc_builtin_macro] macro_rules! include { () => {} }\n\
            pub mod shared { pub struct Visible; pub(crate) struct Restricted; }\n\
            macro_rules! write_bodies {\n\
                ($($name:ident),*) => { $(fn $name() { fn nested() { struct Local($crate::shared::Visible); } })* };\n\
            }\n\
            write_bodies!(w0, w1, w2, w3, w4, w5, w6, w7, w8);\n\
            #[macro_export]\n\
            macro_rules! gen_pair {\n\
                ($a:ident, $b:ident) => {\n\
                    pub struct $a;\n\
                    pub mod $b { pub struct Inner; }\n\
                };\n\
            }\n\
            macro_rules! def_concat_shadow {\n\
                () => {\n\
                    macro_rules! concat { ($x:expr) => { $x }; }\n\
                    pub struct ShadowDefined;\n\
                };\n\
            }\n\
            macro_rules! use_lit {\n\
                ($name:ident, $val:expr) => {\n\
                    pub const $name: &str = $val;\n\
                };\n\
            }\n\
            def_concat_shadow!();\n\
            gen_pair!(RootA, mod_a);\n\
            gen_pair!(RootB, mod_b);\n\
            gen_pair!(RootC, mod_c);\n\
            gen_pair!(RootD, mod_d);\n\
            gen_pair!(RootE, mod_e);\n\
            include!(\"included.rs\");\n\
            use_lit!(LIT_A, \"hello\");\n",
            h_alloc,
        );
        for i in 0..20usize {
            writeln!(root_src, "pub mod m{i};").expect("fixture source");
        }
        let root_text: &str = fixture_bump.alloc_str(&root_src);
        file_entries.push(("/pkg/src/lib.rs", root_text));
        file_entries.push(("/pkg/src/included.rs", "pub struct FromInclude;\n"));
        for i in 0..20usize {
            let mut path_s = GuardedString::new_in(h_alloc);
            write!(path_s, "/pkg/src/m{i}.rs").expect("fixture path");
            let path: &str = fixture_bump.alloc_str(&path_s);
            let mut body_s = GuardedString::new_in(h_alloc);
            write!(
                body_s,
                "pub use crate::shared::*;\n\
                fn hidden() {{}}\n\
                macro_rules! local_m{i} {{ ($t:ident) => {{ pub struct $t; }}; }}\n\
                local_m{i}!(Item{i}A);\n\
                local_m{i}!(Item{i}B);\n\
                pub enum E{i} {{ V0, V1 }}\n\
                pub fn f{i}() -> E{i} {{\n\
                    fn nested() {{ struct Local; impl Local {{ fn inner() {{}} }} }}\n\
                    E{i}::V0\n\
                }}\n"
            ).expect("fixture body");
            let body: &str = fixture_bump.alloc_str(&body_s);
            file_entries.push((path, body));
        }
        let sources = FixtureSources(&file_entries);
        let input = CrateInput {
            name: "par_det_crate",
            key: CrateItemKey(ContentId::of("blaze-scope par determinism", b"crate")),
            edition: Edition::E2021,
            implicit: Implicit { std: StdIs::Rust, prelude: Prelude::Rust(edition::Edition::Edition2021), proc_macro: false, entry: false },
            root: "/pkg/src/lib.rs",
            shown_from: "/pkg",
            features: &[],
            deps: &[],
            cfg: &[],
            #[cfg(feature = "build-script")]
            script: None,
        };

        fn records<'n: 'b, 'b>(names: &CrateNames<'n>, bump: Bump<'b>) -> (
            blaze_surface::RecordBytes<'b>, blaze_surface::RecordBytes<'b>,
            blaze_surface::RecordBytes<'b>, GuardedVec<'b, u8>,
        ) {
            use crate::names_cells::{Section, crate_table};
            let record = crate::names_record::encode(Arena::of(bump), names).expect("names record");
            let items = crate::items_record::encode(names, bump.alloc()).expect("items record");
            let held = crate::held_bodies_record::write(names, bump.alloc()).expect("held bodies");
            let wholes = [(Section::Names, record.as_slice()), (Section::Items, items.as_slice())];
            let cells = crate_table(names, &record, &items, &wholes, bump).expect("solved cell table");
            (record, items, held, cells)
        }

        for scopes in [BlockScopes::Modules, BlockScopes::Bodies] {
            let serial_frame = Frame::new(Tag::Nameres).expect("serial frame");
            let serial_erased = Erased::new(&serial_frame);
            let bump = serial_erased.bump();
            let prepares = Prepares::new_in(bump);
            // The held-body baseline also checks that four workers without an arena
            // never receive a map. Reverse locally if that gate ever breaks.
            let serial = match scopes {
                BlockScopes::Modules => resolve_crate_verified_with(
                    &input, &[], Sysroot::default(), &sources, 0, &Serial, prepares,
                    ResolveOpts::default(), bump,
                ),
                BlockScopes::Bodies => {
                    let driver = ThreadPar { scopes, reverse: true, ..ThreadPar::new(4) };
                    let result = resolve_crate_verified_with(
                        &input, &[], Sysroot::default(), &sources, 0, &driver, prepares,
                        ResolveOpts { write_inner: true, parallel_bump: None, par_workers: 4 }, bump,
                    );
                    assert_eq!(driver.map_calls.load(Ordering::Relaxed), 0, "map without a parallel arena");
                    result
                }
            }.expect("serial resolve");
            assert!(!serial.inner.is_empty());
            if scopes == BlockScopes::Bodies {
                assert!(serial.names.bodies.iter().filter(|b| b.writer.is_none()).count() >= 20);
                assert!(serial.names.bodies.iter().filter(|b| b.writer.is_some()).count() >= 9);
            }
            let expected = records(serial.names, bump);

            for write_inner in [true, false] {
                for reverse in [true, false] {
                    // Cold caches and a separate coordinator frame for every schedule.
                    let shared = with alloc = h_alloc { guard(blaze_own::cap::Box::new(SharedBump::new(512 << 20, Tag::Nameres).expect("shared arena")), h_alloc) };
                    let parallel_bump = Bump::of(&*shared.0);
                    let frame = Frame::new(Tag::Nameres).expect("parallel frame");
                    let erased = Erased::new(&frame);
                    let local = erased.bump();
                    let par = ThreadPar { scopes, reverse, ..ThreadPar::new(4) };
                    let got = resolve_crate_verified_with(
                        &input, &[], Sysroot::default(), &sources, 0, &par, Prepares::new_in(parallel_bump),
                        ResolveOpts { write_inner, parallel_bump: Some(parallel_bump), par_workers: 4 }, local,
                    ).expect("parallel resolve");
                    // A second expansion wave must never mask a missing parallel phase.
                    for stage in [Stage::Lower, Stage::Decls, Stage::Expand, Stage::Write] {
                        assert_ne!(par.mapped_stages.load(Ordering::Relaxed) & (1 << stage_index(stage)), 0, "{scopes:?} missed {stage:?}");
                    }
                    for part in [NamesPart::Blocks, NamesPart::Scopes] {
                        assert_ne!(par.mapped_parts.load(Ordering::Relaxed) & (1 << part_index(part)), 0, "{scopes:?} missed {part:?}");
                    }
                    assert_eq!(got.record[..], serial.record[..], "exports");
                    if write_inner {
                        assert_eq!(got.inner[..], serial.inner[..], "inner");
                    } else {
                        assert!(got.inner.is_empty());
                    }
                    let actual = records(got.names, local);
                    assert_eq!(actual.0[..], expected.0[..], "names");
                    assert_eq!(actual.1[..], expected.1[..], "items");
                    assert_eq!(actual.2[..], expected.2[..], "held bodies");
                    assert_eq!(actual.3[..], expected.3[..], "cell table");
                    assert_eq!(got.names.expansions.len(), serial.names.expansions.len());
                    for (call, s_exp) in serial.names.expansions.iter() {
                        let p_exp = got.names.expansions.get(call).expect("missing expansion");
                        assert_eq!(p_exp.made.map(|m| m.text), s_exp.made.map(|m| m.text), "expansion text for {call:?}");
                        assert_eq!(p_exp.made.map(|m| m.origins), s_exp.made.map(|m| m.origins), "origins for {call:?}");
                    }
                }
            }
        }
    }

    /// What the crate's parallel arena (`ResolveOpts::parallel_bump`; blaze-cli names/scope.rs
    /// `PAR_ARENA`) must be sized by: it is never reset within a crate, so it holds the SUM of
    /// the outputs of every call a wave expands in parallel (text, tokens, places, outline,
    /// lowered items), not the largest one. One crate, eight `wide!` calls in one wave, each
    /// writing 2,048 items (objc2-foundation's `extern_methods!` blocks, in miniature): in a
    /// 1 MiB arena the parallel solve is refused by the arena itself (its root says
    /// `Exhausted` at its own reservation; the per-call scratch frames have room), and with
    /// nothing else changed but the arena's reservation it completes and names what the serial
    /// solve names (rule 23: the reservation removed as the cause, the refusal goes). It was a
    /// hidden 1 GiB in blaze-cli, below the task's 4 GiB, until objc2-foundation filled it.
    #[test]
    fn parallel_arena_holds_the_sum_of_a_waves_expansions() {
        const CALLS: usize = 8;
        const ITEMS: usize = 2048;
        let holder_root = Root::new(RootOpts::TEST_ARENA).expect("fixture holder root");
        let h_alloc = holder_root.alloc();
        let mut root_src = GuardedString::from_str_in("#![no_core]\nmacro_rules! wide { ($($name:ident)*) => { $(pub struct $name;)* }; }\n", h_alloc);
        for c in 0..CALLS {
            root_src.push_str("wide!(");
            for i in 0..ITEMS {
                write!(root_src, " W{c}_{i}").expect("fixture invocation");
            }
            root_src.push_str(");\n");
        }
        let file_entries = [("/pkg/src/lib.rs", root_src.as_str())];
        let sources = FixtureSources(&file_entries);
        let input = CrateInput {
            name: "wide_crate",
            key: CrateItemKey(ContentId::of("blaze-scope parallel arena", b"crate")),
            edition: Edition::E2021,
            implicit: Implicit { std: StdIs::Rust, prelude: Prelude::Rust(edition::Edition::Edition2021), proc_macro: false, entry: false },
            root: "/pkg/src/lib.rs",
            shown_from: "/pkg",
            features: &[],
            deps: &[],
            cfg: &[],
            #[cfg(feature = "build-script")]
            script: None,
        };

        let serial_frame = Frame::new(Tag::Nameres).expect("serial frame");
        let serial_erased = Erased::new(&serial_frame);
        let serial_bump = serial_erased.bump();
        let serial = resolve_crate_verified_with(
            &input,
            &[],
            Sysroot::default(),
            &sources,
            0,
            &Serial,
            Prepares::new_in(serial_bump),
            ResolveOpts { write_inner: false, parallel_bump: None, par_workers: 1 },
            serial_bump,
        )
        .expect("serial resolve");
        let serial_items = crate::items_record::encode(serial.names, serial_bump.alloc()).expect("serial items record");

        // One parallel solve of the crate with an arena of `reserve` bytes: the solve's items
        // record, or (it panicked: the arena refused) the arena root's own refusal.
        let solve = |reserve: usize| -> Result<GuardedVec<'_, u8>, blaze_mem::MemError> {
            let prepares_box = with alloc = h_alloc { guard(blaze_own::cap::Box::new(SharedBump::new(512 << 20, Tag::Nameres).expect("shared arena")), h_alloc) };
            let arena_box = with alloc = h_alloc { guard(blaze_own::cap::Box::new(SharedBump::new(reserve, Tag::Nameres).expect("shared arena")), h_alloc) };
            let par_frame = Frame::new(Tag::Nameres).expect("par frame");
            let par_erased = Erased::new(&par_frame);
            let par_local = par_erased.bump();
            let par = ThreadPar::new(4);
            let ran = std::panic::catch_unwind(core::panic::AssertUnwindSafe(|| {
                let done = resolve_crate_verified_with(
                    &input,
                    &[],
                    Sysroot::default(),
                    &sources,
                    0,
                    &par,
                    Prepares::new_in(Bump::of(&*prepares_box.0)),
                    ResolveOpts { write_inner: false, parallel_bump: Some(Bump::of(&*arena_box.0)), par_workers: 4 },
                    par_local,
                )
                .expect("parallel resolve");
                let items = crate::items_record::encode(done.names, par_local.alloc()).expect("par items record");
                GuardedVec::from_slice_in(&*items, h_alloc)
            }));
            assert!(par.map_calls.load(Ordering::Relaxed) >= 1, "the wave ran through `par.map`");
            ran.map_err(|payload| arena_box.0.refused_why().unwrap_or_else(|| std::panic::resume_unwind(payload)))
        };

        match solve(1 << 20) {
            Err(blaze_mem::MemError::Exhausted { reserved, .. }) => assert_eq!(reserved, 1 << 20, "the 1 MiB arena itself refused"),
            Err(other) => panic!("the parallel solve failed, but not by the arena's reservation: {other:?}"),
            Ok(_) => panic!("{CALLS} calls of {ITEMS} items each fit a 1 MiB arena: the fixture no longer exceeds it"),
        }
        let fits = solve(512 << 20).expect("the same crate with a 512 MiB arena solves");
        assert_eq!(&*fits, &*serial_items, "the parallel solve names what the serial one does");
    }

    #[test]
    fn same_crate_local_inner_marks_are_counted_as_indispensable() {
        use blaze_expand::{Call, CallSite, Ctx, DefAt, DefSite, Export, LocalInner, MacroDefinition, Transparency, expand, lex};
        let alloc = blaze_own::testing::heap().alloc();
        let here = CrateItemKey(ContentId::of("resolve roots_written_for test", b"here"));
        let other = CrateItemKey(ContentId::of("resolve roots_written_for test", b"other"));
        struct NoCx;
        impl blaze_expand::ExpandCx for NoCx {
            fn env(&self, _: &str) -> Result<Option<&str>, blaze_expand::HostError> { Ok(None) }
            fn cfg(&self, _: &blaze_expand::TokenStream<'_>) -> Result<bool, blaze_expand::HostError> { Ok(false) }
            fn include(&self, _: &str, _: blaze_expand::IncludeAs) -> Result<blaze_expand::Included<'_>, blaze_expand::HostError> { Ok(blaze_expand::Included::Missing) }
            fn place(&self, _: blaze_expand::PlaceOf) -> Result<blaze_expand::Place<'_>, blaze_expand::HostError> { Ok(blaze_expand::Place::Number(1)) }
            fn run_proc_macro<'a>(&self, _: &MacroDefinition<'_>, _: blaze_expand::ProcCall<'_>, _: Alloc<'a>) -> Result<blaze_expand::Produced<'a>, blaze_expand::HostError> {
                Err(blaze_expand::HostError { ask: blaze_expand::HostAsk::ProcMacro, why: blaze_expand::HostWhy::Refused })
            }
        }
        let expand_one = |krate: CrateItemKey, local_inner: LocalInner, transparency: Option<Transparency>| {
            let body = lex("() => { helper!(); };", Edition::E2021, alloc).expect("lexes");
            let def = MacroDefinition::rules(
                body,
                DefAt { site: DefSite { krate, module: None }, edition: Edition::E2021, export: Export::Exported, local_inner, transparency },
            );
            let input = lex("", Edition::E2021, alloc).expect("lexes");
            let site = CallSite { edition: Edition::E2021, panic_edition: Edition::E2021, ctx: Ctx::root(Edition::E2021) };
            match expand(&def, &Call::fn_like(&input, site), &NoCx, alloc).expect("expands") {
                blaze_expand::Expanded::Expansion(e) => e,
                blaze_expand::Expanded::NeedsExpanded(_) => panic!("not eager"),
            }
        };

        // Same-crate `local_inner_macros`: indispensable even with empty `roots` (`krate == here`)!
        let same_local_inner = expand_one(here, LocalInner::Yes, None);
        assert!(roots_written_for(&[], &same_local_inner, here) > 0, "same-crate local_inner mark must be counted");

        // Foreign `local_inner_macros`: also indispensable.
        let foreign_local_inner = expand_one(other, LocalInner::Yes, None);
        assert!(roots_written_for(&[], &foreign_local_inner, here) > 0, "foreign local_inner mark must be counted");

        // Control: same-crate without `local_inner_macros` and no foreign `$crate` roots -> 0.
        let same_plain = expand_one(here, LocalInner::No, None);
        assert_eq!(roots_written_for(&[], &same_plain, here), 0, "plain same-crate expansion needs no foreign root guard");

        // Control: transparent mark with `local_inner_macros` does not count.
        let transparent_local_inner = expand_one(here, LocalInner::Yes, Some(Transparency::Transparent));
        assert_eq!(roots_written_for(&[], &transparent_local_inner, here), 0, "transparent mark is skipped");

        // Control: foreign `$crate` root in `roots` counts even without `local_inner_macros`.
        assert_eq!(roots_written_for(&[(0, other)], &same_plain, here), 1);
    }
}
