//! One world for run and check.
//! Tonight it holds the names library's inputs: a project's unit graph made into one
//! [`CrateInput`] per crate, for `blaze_scope::resolve::resolve_crates`.
//!
//! - **Which crates.** blaze-scope's units list, the one home of the crate list (AGENTS.md rule
//!   30; the `list` module's documentation): the target-side units the members reach, each proc
//!   macro, a MEMBER's proc macro's dependency closure again on the macro side (`wasm32-wasip1`,
//!   rule 10, [`Side::Macro`]) or its typed refusal ([`World::refused`]), and the toolchain's
//!   crates they need. Build scripts are not crates of the names set. A kept unit's dependency
//!   on a unit not kept is the list's typed error ([`WorldError::Units`]), never an index made up.
//! - **One crate per configuration.** Units with equal inputs (a library built for the host
//!   and for the target, the Mac's host being its target) are one crate: a crate's key is the
//!   digest of its package's identity, kind, edition, root, features, cfg and its dependencies'
//!   keys, computed before any file is read (rule 65).
//! - **Each crate's input.** Its root file, found by the names library's own walker from there;
//!   its extern prelude from the unit's dependency edges (renames as written) plus the implicit
//!   toolchain crates (blaze-unit-graph's `implicit`, through [`Sysroot`]); `proc_macro` as an
//!   edge of a proc-macro crate; its cfg the unit's atoms. A build script's outputs are NOT in
//!   the world (decision D115 (B)): the crate's task reads its unit's `Script` record and joins
//!   it then ([`joined`]: its `cargo::rustc-cfg` atoms, `CrateInput::script`).
//! - **Where files are.** Every crate's paths are `/<tree>/<path in the tree>`: tree 0 the
//!   checkout (workspace members and path dependencies, one tree so a `#[path]` between them
//!   resolves as on disk), then one tree per toolchain pack, then one per fetched package's
//!   record. No path of this machine is in an input (rule 25).
//! - **Order.** The toolchain's crates first, in its manifest's order; then the graph's, sorted
//!   by key: the same graph gives byte-equal inputs ([`World::write`]) whatever order its units
//!   are listed in.
//!
//! The function is sans-IO: the trees are values passed in ([`Packages`] for the fetch store,
//! [`Toolchain::open`] over a `Shelf`, a [`Tree`] for the checkout).

#![no_std]
#![forbid(unsafe_code)]
#![cfg_attr(feature = "std", feature(allocator_api))]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]

#[cfg(any(test, feature = "std"))]
extern crate std;

#[cfg(feature = "std")]
mod checkout;
pub mod check_scope;
pub mod crate_list;
#[cfg(any(test, feature = "std"))]
pub mod fixture;
pub mod lib_features_record;
#[cfg(feature = "std")]
pub mod machine;
#[cfg(feature = "procs")]
pub mod procs;
mod list;
pub mod panic;
mod script;
pub mod script_setting;
#[cfg(test)]
mod script_setting_tests;
#[cfg(feature = "std")]
mod stored_files;
mod toolchain;
#[cfg(test)]
mod tests;

use core::fmt;

use blaze_build_script::guarded::{GuardedString, GuardedVec};
use blaze_fetch::PackView;
use blaze_id::{ContentId, CrateItemKey};
use blaze_manifest::lock::{Lock, LockId};
use blaze_own::found::{Found, Unread};
use blaze_own::{Alloc, Bump, cap::Vec};
use blaze_scope::crate_env::{CrateEnv, MemberDirError, RepoDirError};
use blaze_scope::graph::Sysroot;
use blaze_scope::resolve::{CrateInput, Names, NamesError, SourceTexts, resolve_crates};
use blaze_scope::task::Par;
use blaze_scope::units::{RefusedCrate, UnitsError};
use blaze_unit_graph::{SourceError, StoreSources, UnitId};
use blaze_unit_graph::sources::Records;

#[cfg(feature = "std")]
pub use checkout::Checkout;
pub use list::{Listed, ScriptWorld, Side, crate_list, needs, open_list, open_list_light, script_world, world, world_from_list};
pub use script::{ScriptRecords, ScriptRecordsError, joined, script_subject};
#[cfg(feature = "std")]
pub use machine::StoredFileFetchMachine;
#[cfg(feature = "std")]
pub use stored_files::StoredFiles;
pub use toolchain::{Needs, Toolchain, ToolchainCrate};

/// Scratch storage paired with the allocator that owns its buffer.
pub(crate) struct Scoped<'a, T>(Vec<T>, Alloc<'a>);

impl<'a, T> Scoped<'a, T> {
    fn new(#[blaze::consumes] values: Vec<T>, alloc: Alloc<'a>) -> Self {
        Self(values, alloc)
    }

    // Arm every sibling before the first deallocation. Locals drop in reverse order.
    fn take(#[blaze::consumes] values: &mut Vec<T>, alloc: Alloc<'a>) -> Self {
        Self::new(blaze_own::replace_linear(values, Vec::new()), alloc)
    }
}

impl<T> core::ops::Deref for Scoped<'_, T> {
    type Target = Vec<T>;

    fn deref(&self) -> &Self::Target {
        &self.0
    }
}

impl<T> core::ops::DerefMut for Scoped<'_, T> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0
    }
}

impl<T> Drop for Scoped<'_, T> {
    fn drop(&mut self) {
        with alloc = self.1 { self.0.clear_and_free(); }
    }
}

#[cfg(test)]
#[track_caller]
fn must_ok<T, E: fmt::Debug>(result: Result<T, E>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("expected Ok, got Err({error:?})"),
    }
}

#[cfg(test)]
#[track_caller]
fn must_some<T>(option: Option<T>) -> T {
    match option {
        Some(value) => value,
        None => panic!("expected Some, got None"),
    }
}

#[cfg(test)]
#[track_caller]
fn must_err<T, E>(result: Result<T, E>) -> E {
    match result {
        Err(error) => error,
        Ok(_) => panic!("expected Err, got Ok"),
    }
}

// World indices are u32 on disk. All supported hosts can address every index.
const _: () = assert!(usize::BITS >= u32::BITS && usize::BITS <= u64::BITS);

fn index(n: u32) -> usize {
    usize::try_from(n).unwrap_or(usize::MAX)
}

fn manifest_error<'w>(
    id: blaze_toolchain::ToolchainId,
    shelf: blaze_toolchain::shelf::ShelfAt,
    why: blaze_toolchain::record::RecordRefused,
) -> WorldError<'w> {
    use blaze_toolchain::shelf::{ToolchainError, What, Why};
    WorldError::Toolchain(ToolchainError { toolchain: id, what: What::Manifest, digest: id.0, shelf, why: Why::Record(why) })
}

// A shelf's AsRef implementation need not return the same slice on every call.
fn manifest_view<'b, 'w>(
    bytes: &'b [u8],
    id: blaze_toolchain::ToolchainId,
    shelf: &impl blaze_toolchain::Shelf,
) -> Result<blaze_toolchain::ToolchainView<'b>, WorldError<'w>> {
    blaze_toolchain::ToolchainView::open(bytes, id).map_err(|why| manifest_error(id, shelf.at(), why))
}

/// A tree of files a crate is read from: a path is `/`-separated, relative to the tree's root,
/// without `.` or `..`.
pub trait Tree {
    /// Optional checkout inventory for a tree-relative root. Return paths in
    /// [`SourceTexts::dir_modules`] form, held by the tree or the world arena.
    fn dir_modules<'w>(&'w self, _root: &str, _bump: Bump<'w>) -> Result<Option<&'w [&'w str]>, Unread<'w>> {
        Ok(None)
    }

    /// A TABLE's bytes of the file at `path`, or `None` when the table has none: the form for a
    /// tree that cannot fail to read (a test's table, an empty tree), reached through
    /// [`Tree::source`]'s default as [`Found::of_table`]. A tree that reads a disk or a store
    /// gives [`Tree::source`] itself, with its failures as [`Found::Unknown`], as
    /// [`SourceTexts::source`] does one level up.
    fn file(&self, path: &str) -> Option<&[u8]> {
        let _ = path;
        None
    }

    /// The bytes of the file at `path`: [`Found::Known`], [`Found::Absent`] when the tree has
    /// none, or [`Found::Unknown`] when it could not be read (a permission, the driver): the
    /// asker fails naming the file, never reads it as absent. By default the table's
    /// [`Tree::file`].
    fn source(&self, path: &str) -> Found<&[u8], Unread<'_>> {
        Found::of_table(self.file(path))
    }
}

/// Whether a checkout path package is a workspace member or an external path package (from
/// `[patch.*]` or a path dependency outside `workspace.members`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PathKind {
    Member,
    External,
}

/// One path package in the checkout (tree 0): its lock entry, directory (relative to the
/// checkout root), and whether it is a workspace member or an external path dependency.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CheckoutPath<'w> {
    pub id: LockId,
    pub dir: &'w str,
    pub kind: PathKind,
}

/// Where a package's files are.
#[derive(Clone, Copy)]
pub enum Place<'w> {
    /// A workspace member in the checkout (tree 0), under this directory (relative to the
    /// checkout's root, no trailing `/`; `""` for the root).
    Checkout { dir: &'w str },
    /// A non-member path package in the checkout (tree 0), e.g. from `[patch.*]` or a path
    /// dependency outside `workspace.members`: files are read from tree 0 under `dir`, and it
    /// is treated as a dependency rather than a workspace member.
    Path { dir: &'w str },
    /// In a record of the fetch store, under this directory of it (`""` for a crate; a git
    /// package's directory in its commit).
    Pack { view: PackView<'w>, dir: &'w str },
}

/// Where each locked package's files are: the caller's store and checkout.
pub trait Packages<'w> {
    fn place(&mut self, package: LockId) -> Result<Place<'w>, WorldError<'w>>;
}

/// The fetch store and the checkout's path packages: a registry or git package from its record
/// (`StoreSources::files`), a path package from the directory the caller's layout found it in.
pub struct Fetched<'s, 'l, 'w, R: Records<'w>> {
    pub store: &'s mut StoreSources<'l, 'w, 'w, R>,
    /// Each path package in the checkout, by lock id.
    pub paths: &'s [CheckoutPath<'w>],
    pub lock: &'l Lock<'w>,
    pub alloc: Bump<'w>,
}

fn checkout_place<'w>(paths: &[CheckoutPath<'w>], package: LockId, name: &str, bump: Bump<'w>) -> Result<Place<'w>, WorldError<'w>> {
    let mut entries = paths.iter().filter(|entry| entry.id == package);
    let Some(first) = entries.next() else {
        return Err(WorldError::PathNotPlaced { package: bump.alloc_str(name) });
    };
    if entries.any(|entry| entry != first) {
        return Err(WorldError::PathNotPlaced { package: bump.alloc_str(name) });
    }
    Ok(match first.kind {
        PathKind::Member => Place::Checkout { dir: first.dir },
        PathKind::External => Place::Path { dir: first.dir },
    })
}

impl<'w, R: Records<'w>> Packages<'w> for Fetched<'_, '_, 'w, R> {
    fn place(&mut self, package: LockId) -> Result<Place<'w>, WorldError<'w>> {
        let p = self.lock.packages.get(package.index()).ok_or(WorldError::SourceRecord { package: "invalid lock package index" })?;
        if matches!(p.source, blaze_manifest::lock::LockSource::Path) {
            return checkout_place(self.paths, package, &p.name, self.alloc);
        }
        let (view, dir) = self.store.files(package).map_err(WorldError::Source)?;
        Ok(Place::Pack { view, dir: self.alloc.alloc_str(&dir) })
    }
}

/// What a crate is made from.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Origin {
    /// A toolchain unit (its index in the toolchain manifest's unit list).
    Toolchain(u32),
    /// The first unit of the graph (in the graph's order) with these inputs.
    Unit(UnitId),
}

/// Whether a crate has a build script whose outputs its tasks read (decision D115 (B)).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Script {
    /// Its package has no build script.
    None,
    /// It has one, run for THIS crate's side (ruling D115 (2): a macro-side copy reads its
    /// macro-side run, TARGET wasm32-wasip1): each task of the crate Needs the `Script` record
    /// named by `subject` ([`script_subject`]) and joins it ([`joined`]); the world's input
    /// holds the unit's cfg alone and no record.
    Read { subject: ContentId },
}

/// One crate of the world.
#[derive(Clone, Copy)]
pub struct Crate<'w> {
    pub input: CrateInput<'w>,
    pub origin: Origin,
    /// How many units of the graph are this crate (0 for the toolchain's).
    pub units: u32,
    pub script: Script,
    pub proc_macro: bool,
    /// Whether this crate belongs to a workspace member (`Place::Checkout`), as opposed to an
    /// external path package (`Place::Path`), fetched package, or toolchain crate.
    pub member: bool,
    /// The package's name and version, as the lock writes them (the toolchain's crate's for its).
    pub package: &'w str,
    pub version: &'w str,
    /// Which side it is built for: a member proc macro, its library test harness, their
    /// dependencies (and that side's toolchain crates) are [`Side::Macro`]'s.
    pub side: Side,
}

impl Crate<'_> {
    pub const fn forces_cap_prelude(&self) -> bool {
        self.input.implicit.forces_cap_prelude()
    }

    pub const fn forces_auto_drop_with(&self) -> bool {
        self.input.implicit.forces_auto_drop_with()
    }

    pub const fn forces_native_entry_and_test(&self) -> bool {
        self.input.implicit.forces_native_entry_and_test()
    }

    pub const fn forces_comptime_type_position(&self) -> bool {
        self.input.implicit.forces_comptime_type_position()
    }

    pub const fn forces_safe_defaults(&self) -> bool {
        self.input.implicit.forces_safe_defaults()
    }

    pub const fn forces_explicit_effects(&self) -> bool {
        self.input.implicit.forces_explicit_effects()
    }

    pub const fn forces_single_canonical_syntax(&self) -> bool {
        self.input.implicit.forces_single_canonical_syntax()
    }

    pub const fn forces_checked_arith(&self) -> bool {
        self.input.implicit.forces_checked_arith()
    }

    pub const fn forces_named_ambiguous_args(&self) -> bool {
        self.input.implicit.forces_named_ambiguous_args()
    }

    pub const fn denies_glob_imports(&self) -> bool {
        self.input.implicit.denies_glob_imports()
    }

    pub const fn forces_witness_diagnostics(&self) -> bool {
        self.input.implicit.forces_witness_diagnostics()
    }
}

/// Every crate's input, and where their files are.
pub struct World<'w> {
    pub crates: GuardedVec<'w, Crate<'w>>,
    pub texts: Texts<'w>,
    pub sysroot: Sysroot,
    /// The toolchain's crates are the first this many.
    pub toolchain_crates: u32,
    /// Per unit of the graph, the crate it is, `None` when it is not one of the names set.
    pub crate_of_unit: GuardedVec<'w, Option<u32>>,
    /// The source corrections (D58) read, one per package, in placement order.
    pub corrections: GuardedVec<'w, Corrected<'w>>,
    /// The crates that cannot be made, each at its index in [`Self::crates`] with its typed
    /// refusal (the list's: a member proc macro with no `wasm32-wasip1` cut is
    /// [`UnitsError::NoMacroToolchain`]). Sorted by index, each once. Whoever asks for such a
    /// crate's names is given this, naming it (rule 20); it is never dropped.
    pub refused: GuardedVec<'w, RefusedCrate<'w>>,
}

impl<'w> World<'w> {
    /// Why the crate at `krate` cannot be made, when it cannot ([`Self::refused`]).
    pub fn refusal(&self, krate: usize) -> Option<&UnitsError<'w>> {
        match self.refused.binary_search_by_key(&krate, |r| r.krate) {
            Ok(index) => self.refused.get(index).map(|r| &r.why),
            Err(_) => None,
        }
    }

    /// The inputs `resolve_crates` takes, in crate order.
    pub fn inputs(&self, alloc: Alloc<'w>) -> GuardedVec<'w, CrateInput<'w>> {
        let mut out = GuardedVec::with_capacity_in(self.crates.len(), alloc);
        out.extend_from_iter(self.crates.iter().map(|c| c.input));
        out
    }

    /// Every crate's names, resolved together.
    pub fn resolve<P: Par>(&self, inputs: &[CrateInput<'w>], par: &P, alloc: Bump<'w>) -> Result<Names<'w>, NamesError<'w>> {
        resolve_crates(inputs, self.sysroot, &self.texts, par, alloc)
    }

    /// Every input as bytes, in crate order: what two builders of one graph write equal.
    /// Variable lengths and indices in the crate and refusal rows use a u32 prefix.
    /// A prefix of u32::MAX is followed by the full eight-byte value.
    pub fn write(&self, out: &mut GuardedVec<'_, u8>) {
        // Preserve compact fields below u32::MAX. Escape larger values, including
        // the marker itself, so different inputs cannot alias by truncation.
        let number = |out: &mut GuardedVec<'_, u8>, n: usize| {
            match u32::try_from(n) {
                Ok(small) if small != u32::MAX => out.extend_from_slice(&small.to_le_bytes()),
                Ok(_) | Err(_) => {
                    out.extend_from_slice(&u32::MAX.to_le_bytes());
                    out.extend_from_slice(&len_bytes(n));
                }
            }
        };
        let text = |out: &mut GuardedVec<'_, u8>, s: &str| {
            number(out, s.len());
            out.extend_from_slice(s.as_bytes());
        };
        for id in self.sysroot.all() {
            out.extend_from_slice(&id.map_or(u32::MAX, |it| it.0).to_le_bytes());
        }
        out.extend_from_slice(&len_bytes(self.crates.len()));
        for c in self.crates.iter() {
            text(out, c.package);
            text(out, c.version);
            out.push(u8::from(c.member));
            let i = &c.input;
            text(out, i.name);
            out.extend_from_slice(&i.key.0.0);
            out.push(i.edition.byte());
            out.extend_from_slice(&implicit_bytes(&i.implicit));
            text(out, i.root);
            text(out, i.shown_from);
            number(out, i.features.len());
            for f in i.features {
                text(out, f);
            }
            number(out, i.deps.len());
            for (name, at) in i.deps {
                text(out, name);
                number(out, *at);
            }
            number(out, i.cfg.len());
            for (name, value) in i.cfg {
                text(out, name);
                match value {
                    Some(v) => {
                        out.push(1);
                        text(out, v);
                    }
                    None => out.push(0),
                }
            }
            match c.script {
                Script::None => out.push(0),
                Script::Read { subject } => {
                    out.push(1);
                    out.extend_from_slice(&subject.0);
                }
            }
            out.push(u8::from(c.proc_macro));
            out.push(crate_list::side_byte(c.side));
        }
        number(out, self.refused.len());
        for r in self.refused.iter() {
            number(out, r.krate);
        }
    }
}

/// Lengths occupy eight little-endian bytes even on 32-bit hosts.
fn len_bytes(n: usize) -> [u8; 8] {
    let mut bytes = [0; 8];
    for (slot, byte) in bytes.iter_mut().zip(n.to_le_bytes()) {
        *slot = byte;
    }
    bytes
}

/// A fixed encoding shared by the world, crate key and implicit extern key.
fn implicit_bytes(i: &blaze_unit_graph::Implicit) -> [u8; 5] {
    use blaze_unit_graph::{Prelude, StdIs};
    // Preserve the edition wire tags (Blaze 2026.11 / 2027 and Rust 2015 through 2024).
    let blaze_tag = |version: &str| u8::from(version == "2027");
    let std = match i.std {
        StdIs::Rust => 0,
        StdIs::Bstd(edition) => 1 + blaze_tag(edition.version()),
    };
    let (kind, edition) = match i.prelude {
        Prelude::Rust(edition) => (0, u8::from(edition.at_least_2018()) + u8::from(edition.at_least_2021()) + u8::from(edition.at_least_2024())),
        Prelude::Blaze(edition) => (1, blaze_tag(edition.version())),
    };
    [std, kind, edition, u8::from(i.proc_macro), u8::from(i.entry)]
}

/// Where a tree's pack is kept, by content, never by a path of this machine (rule 25): what a
/// reader that makes no world opens it by, through the crate list's tree table
/// (crate_list.rs, blaze-cli body_types.rs `Kept::packs`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PackOrigin {
    /// A toolchain crate's pack on the toolchain's shelf: the file named by its BLAKE3, which is
    /// the pack's footer (`blaze_toolchain::shelf::open_pack` checked the two are one).
    Shelf { digest: [u8; 32] },
    /// A fetched package's record in the machine's sources store, at the key the lock's fetch
    /// plan gives its unit (`blaze_fetch::SourceId::key`).
    Source { key: ContentId },
}

/// The texts `resolve_crates` reads: tree 0 the checkout, then each pack.
pub struct Texts<'w> {
    checkout: &'w dyn Tree,
    packs: &'w [PackView<'w>],
    /// Each pack's origin, in [`Self::packs`]'s order: tree `k` (1 and up) is `origins[k - 1]`.
    origins: &'w mut [PackOrigin],
    /// Files read corrected (D58): `(tree, path in it, corrected text)`, read in place of the
    /// pack's bytes.
    corrected: &'w [(u32, &'w str, &'w str)],
    /// Each crate's environment, by crate index ([`SourceTexts::crate_env`]): what its `env!`
    /// reads, `CARGO_MANIFEST_DIR` the root it sees (D96).
    envs: Vec<CrateEnv<'w>>,
    /// World arena for decompressing compressed `BLZFPK04` pack files on read.
    bump: Bump<'w>,
}

impl Drop for Texts<'_> {
    fn drop(&mut self) {
        with alloc = self.bump.alloc() { self.envs.clear_and_free(); }
    }
}

impl<'w> Texts<'w> {
    // Some consumers keep World for the lifetime of the process. Freeze the copyable
    // tables here so the builder's guards always run, even for those callers.
    fn freeze(
        checkout: &'w dyn Tree,
        packs: &[PackView<'w>],
        origins: &[PackOrigin],
        corrected: &[(u32, &'w str, &'w str)],
        envs: &mut Vec<CrateEnv<'w>>,
        bump: Bump<'w>,
    ) -> Self {
        Self {
            checkout,
            packs: bump.alloc_slice_copy(packs),
            origins: bump.alloc_slice_copy(origins),
            corrected: bump.alloc_slice_copy(corrected),
            envs: blaze_own::replace_linear(envs, Vec::new()),
            bump,
        }
    }

    /// The trees after the checkout: the toolchain's packs, then the fetched packages'.
    pub fn packs(&self) -> &[PackView<'w>] {
        self.packs
    }

    /// Where each pack of [`Self::packs`] is kept, in the same order.
    pub fn origins(&self) -> &[PackOrigin] {
        self.origins
    }

    /// The files read corrected (D58), each `(tree, path in it, corrected text)`: what a reader
    /// of the packs without the checkout (a pool worker's, blaze-cli body_types.rs) reads in
    /// place of the pack's bytes, as [`SourceTexts::read`] here does.
    pub fn corrected(&self) -> &[(u32, &'w str, &'w str)] {
        self.corrected
    }
}

impl<'w> Texts<'w> {
    /// The bytes at `path` (`/<tree>/<path in it>`), read corrected (D58) where a correction
    /// was made: `Absent` for a path in no tree or a file no tree holds; `Unknown` when the
    /// checkout's read failed for another reason than absence, or a pack refused the read (a
    /// submodule's path, a compressed file that does not inflate). Each cause is held in the
    /// world's arena (`self.bump`, `'w`), as the seam's lifetime asks.
    fn bytes(&self, path: &str) -> Found<&'w [u8], Unread<'w>> {
        let Some((tree, inner)) = tree_path(path) else {
            return Found::Absent;
        };
        if let Some((_, _, text)) = self.corrected.iter().find(|(t, p, _)| index(*t) == tree && *p == inner) {
            return Found::Known(text.as_bytes());
        }
        match tree {
            0 => self.checkout.source(inner),
            n => {
                let Some(pack) = self.packs.get(n - 1) else { return Found::Absent };
                match pack.read_slice(inner, self.bump) {
                    Ok(Some(bytes)) => Found::Known(bytes),
                    Ok(None) => Found::Absent,
                    Err(refused) => {
                        let why: &'w PackReadRefused = self.bump.alloc_val(PackReadRefused(refused));
                        Found::Unknown(Unread { path: self.bump.alloc_str(path), why })
                    }
                }
            }
        }
    }
}

fn tree_path(path: &str) -> Option<(usize, &str)> {
    let (tree, inner) = path.strip_prefix('/')?.split_once('/')?;
    let Ok(index) = tree.parse::<usize>() else { return None };
    Some((index, inner))
}

/// Both checkout and pack discovery receive paths relative to the root's parent.
/// Discovery removes one layout prefix, so even a literal nested src/ survives.
struct ModuleFiles<'w> {
    bump: Bump<'w>,
    files: Scoped<'w, &'w str>,
}

impl<'w> ModuleFiles<'w> {
    fn new(bump: Bump<'w>) -> Self {
        Self { bump, files: Scoped::new(Vec::new(), bump.alloc()) }
    }

    fn add(&mut self, entry: &str, path: &str) -> Result<(), Unread<'w>> {
        if path != entry && path.ends_with(".rs") {
            with alloc = self.bump.alloc() {
                let name: &'w str = self.bump.alloc_str(&join("src", path));
                self.files.try_push(name).map_err(|_| Unread {
                    path: name, why: &"module inventory allocation refused",
                })?;
            }
        }
        Ok(())
    }

    fn finish(self) -> &'w [&'w str] {
        self.bump.alloc_slice_copy(self.files.as_slice())
    }
}

/// A pack's refusal of a read, as the seam's `Display` (`blaze_fetch::PackRefused` is a `Show`,
/// and this crate does not name blaze-text: its `Debug` names the variant and its fields).
struct PackReadRefused(blaze_fetch::PackRefused);

impl fmt::Display for PackReadRefused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "the pack refused the read: {:?}", self.0)
    }
}

/// A file's bytes that are not UTF-8, as the seam's `Display`.
struct NotUtf8(core::str::Utf8Error);

impl fmt::Display for NotUtf8 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "not UTF-8 ({})", self.0)
    }
}

impl<'w> SourceTexts<'w> for Texts<'w> {
    fn dir_modules(&self, _krate: usize, root: &str) -> Result<Option<&'w [&'w str]>, Unread<'w>> {
        let invalid = || Unread { path: self.bump.alloc_str(root), why: &"invalid world crate root" };
        let (tree, inner) = tree_path(root).ok_or_else(invalid)?;
        if inner.split('/').any(|part| matches!(part, "" | "." | "..")) {
            return Err(invalid());
        }
        let Some(at) = tree.checked_sub(1) else {
            return self.checkout.dir_modules(inner, self.bump);
        };
        let pack = self.packs.get(at).ok_or_else(invalid)?;
        let (prefix, entry) = inner.split_at(inner.rfind('/').map_or(0, |i| i + 1));
        let row = |index| pack.try_entry(index).map_err(|cause| Unread {
            path: self.bump.alloc_str(root),
            why: self.bump.alloc_val(PackReadRefused(cause)),
        });
        // A git pack may contain many packages. Seek to this directory's first
        // row, then walk only its contiguous range of verified metadata.
        let (mut low, mut high) = (0, pack.len());
        while low < high {
            let mid = low + (high - low) / 2;
            if row(mid)?.path < prefix {
                low = mid + 1;
            } else {
                high = mid;
            }
        }
        let mut files = ModuleFiles::new(self.bump);
        for at in low..pack.len() {
            let file = row(at)?;
            let Some(path) = file.path.strip_prefix(prefix) else { break };
            match file.mode {
                blaze_fetch::Mode::File | blaze_fetch::Mode::Exec => files.add(entry, path)?,
                blaze_fetch::Mode::Link | blaze_fetch::Mode::Submodule => {}
            }
        }
        Ok(Some(files.finish()))
    }

    /// The table form, for the readers blaze-scope has not yet moved to
    /// [`SourceTexts::source`] (its `PORT IN PROGRESS` note: the include read, `file_at`,
    /// the front2 wrappers): what they cannot express, an unknown read, they
    /// see as `None`. Feature scanning uses ShelfTexts to preserve the cause.
    /// Every read this crate can answer truly goes through
    /// [`SourceTexts::source`] / [`SourceTexts::source_data`] below; this goes with the trait
    /// method once those callers are ported.
    fn read(&self, krate: usize, path: &str) -> Option<&'w str> {
        match self.source(krate, path) {
            Found::Known(text) => Some(text),
            Found::Absent | Found::Unknown(_) => None,
        }
    }

    fn source(&self, _krate: usize, path: &str) -> Found<&'w str, Unread<'w>> {
        match self.bytes(path) {
            Found::Known(bytes) => match core::str::from_utf8(bytes) {
                Ok(text) => Found::Known(text),
                Err(error) => {
                    let why: &'w NotUtf8 = self.bump.alloc_val(NotUtf8(error));
                    Found::Unknown(Unread { path: self.bump.alloc_str(path), why })
                }
            },
            Found::Absent => Found::Absent,
            Found::Unknown(why) => Found::Unknown(why),
        }
    }

    /// Data (`include_bytes!`, `include_str!`) is bytes: a file that is not UTF-8 is read as it
    /// is, never absent (the table default read it through [`SourceTexts::read`]'s UTF-8 check).
    fn source_data(&self, _krate: usize, _from: &str, path: &str) -> Found<&'w [u8], Unread<'w>> {
        self.bytes(path)
    }

    fn crate_env(&self, krate: usize) -> Option<&CrateEnv<'w>> {
        self.envs.get(krate)
    }
}

/// Why no world: each names the package or crate.
#[derive(Debug)]
pub enum WorldError<'w> {
    /// A fetched package's sources: not in the store, refused, or without its manifest.
    Source(SourceError<'w>),
    /// A path package without one consistent checkout placement.
    PathNotPlaced { package: &'w str },
    /// A decoded or directly constructed Blaze unit declares or reads a build script.
    BlazeEditionBuildScript { package: &'w str },
    /// A decoded or directly constructed Blaze unit is a procedural macro.
    BlazeEditionProcMacro { package: &'w str },
    /// The crate list (blaze-scope's units list) cannot be made: a kept unit depends on one not
    /// kept, a root leaves its package, no sysroot for the triple (each names the crate).
    Units(UnitsError<'w>),
    /// A crate of the list whose toolchain crate was not opened ([`Listed`]'s packs).
    ToolchainCrateNotOpened { krate: &'w str },
    /// A macro-side toolchain crate's root is not under the folder it is read from.
    ToolchainRoot { krate: &'w str, root: &'w str },
    /// The held units' dependencies make a cycle through this crate.
    Cycle { krate: &'w str },
    /// The toolchain: its manifest or a pack.
    Toolchain(blaze_toolchain::ToolchainError),
    /// The toolchain holds no units for the triple.
    NoTarget { triple: &'w str },
    /// std's build-script cfg is not tabled for the triple (`toolchain::STD_SCRIPT_CFG`, interim).
    NoStdScriptCfg { triple: &'w str },
    /// The toolchain holds no crate of a role the graph needs.
    NoToolchainCrate { role: &'static str },
    /// A toolchain crate has an unknown package edition.
    ToolchainEdition { krate: &'w str, written: &'w str },
    /// A toolchain unit kept depends on a unit not kept (not a target-side library).
    ToolchainDependencyNotKept { krate: &'w str, dep: &'w str },
    /// The toolchain's kept crates depend on each other in a cycle, so none of them has a key.
    ToolchainCycle { krate: &'w str },
    /// A toolchain pack read and verified is no pack form.
    Pack { krate: &'w str, cause: blaze_fetch::PackRefused },
    /// The package has no matching crate row, or its source kind or digest does not
    /// match a record in the lock's fetch plan ([`PackOrigin::Source`]).
    SourceRecord { package: &'w str },
    /// A source correction (D58, `blaze_fetch::correct`) refused this package: the words say
    /// which file and why (a stale row, a missing file).
    Correction { package: &'w str, version: &'w str, why: &'w str },
    /// A member's directory cannot be seen at `/workspace/<dir>` (D96).
    MemberDir { package: &'w str, error: MemberDirError<'w> },
    /// A git package's directory in its commit cannot be seen at `/repo/<dir>` (D230).
    RepoDir { package: &'w str, error: RepoDirError<'w> },
    /// A crate's environment cannot be made (its version has not three parts).
    Env(blaze_scope::crate_env::CrateEnvError<'w>),
    /// One crate key names different build-script runs, or distinct lock entries
    /// claim the same build-script subject ([`script_subject`]).
    ScriptClash { first: &'w str, second: &'w str },
}

impl fmt::Display for WorldError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            WorldError::Source(e) => write!(f, "{e}"),
            WorldError::BlazeEditionBuildScript { package } => write!(f, "Blaze package `{package}` cannot have a build script in the unit graph"),
            WorldError::BlazeEditionProcMacro { package } => write!(f, "Blaze package `{package}` cannot be a procedural macro in the unit graph"),
            WorldError::MemberDir { package, error } => write!(f, "the member `{package}`: {error}"),
            WorldError::RepoDir { package, error } => write!(f, "the git package `{package}`: {error}"),
            WorldError::Env(e) => write!(f, "{e}"),
            WorldError::ScriptClash { first, second } => write!(
                f,
                "ambiguous build-script identity for `{first}` and `{second}` (one crate key names different runs or distinct lock entries share a script subject)"
            ),
            WorldError::PathNotPlaced { package } => write!(f, "the path package `{package}` has no unambiguous directory and membership in the workspace layout"),
            WorldError::Correction { package, version, why } => write!(f, "{package} {version}: {why}"),
            WorldError::Units(e) => write!(f, "the crate list: {e}"),
            WorldError::ToolchainCrateNotOpened { krate } => write!(f, "the toolchain crate `{krate}` of the crate list was not opened from the shelf"),
            WorldError::ToolchainRoot { krate, root } => write!(f, "the macro side's toolchain crate `{krate}`: its root `{root}` is not under its folder"),
            WorldError::Cycle { krate } => write!(f, "the crates' dependencies make a cycle through `{krate}`"),
            WorldError::Toolchain(e) => write!(f, "{e}"),
            WorldError::NoTarget { triple } => write!(f, "the toolchain holds no units for `{triple}`"),
            WorldError::NoStdScriptCfg { triple } => {
                write!(f, "std's build-script cfg is not known for `{triple}` (blaze-world toolchain.rs STD_SCRIPT_CFG: its build script is not run yet)")
            }
            WorldError::NoToolchainCrate { role } => write!(f, "the toolchain holds no `{role}` crate, which the graph needs"),
            WorldError::ToolchainEdition { krate, written } => write!(f, "the toolchain crate `{krate}` has the edition `{written}`, neither a Rust edition nor a Blaze edition"),
            WorldError::ToolchainCycle { krate } => write!(f, "the toolchain crate `{krate}` is in a dependency cycle among the toolchain's crates"),
            WorldError::ToolchainDependencyNotKept { krate, dep } => {
                write!(f, "the toolchain crate `{krate}` depends on `{dep}`, which is not a target-side library of the toolchain")
            }
            WorldError::Pack { krate, cause } => write!(f, "the toolchain's pack of `{krate}` was refused: {cause:?}"),
            WorldError::SourceRecord { package } => write!(
                f,
                "no matching crate row or verified source record for `{package}` in the locked fetch plan"
            ),
        }
    }
}

/// `a` then `b`, joined by one `/` (none when either is empty).
fn join<'w>(a: &str, b: &str) -> GuardedString<'w> using alloc: Alloc<'w> {
    let mut out = GuardedString::with_capacity(a.len() + b.len() + 1);
    out.push_str(a);
    if !a.is_empty() && !b.is_empty() && !a.ends_with('/') {
        out.push_str("/");
    }
    out.push_str(b);
    out
}

/// One package's source corrections (D58) applied: each corrected file's text kept under
/// `(tree, path in the pack)` for [`Texts`] to read in place of the pack's, and what was done
/// noted for the output. A row that does not apply cleanly is the package's error.
#[expect(clippy::too_many_arguments, reason = "one call site, the placement loop's state")]
fn correct_pack<'w>(
    row: &blaze_fetch::correct::Row<Alloc<'w>>,
    view: PackView<'w>,
    tree: u32,
    dir: &'w str,
    unit: &'w blaze_unit_graph::Unit<'w>,
    corrected: &mut Vec<(u32, &'w str, &'w str)>,
    used: &mut GuardedVec<'w, Corrected<'w>>,
    bump: Bump<'w>,
) -> Result<(), WorldError<'w>> {
    let alloc = bump.alloc();
    let path_of = |file: &str| -> GuardedString<'w> {
        let mut path = GuardedString::with_capacity_in(dir.len() + file.len() + 1, alloc);
        if !dir.is_empty() {
            path.push_str(dir);
            path.push_str("/");
        }
        path.push_str(file);
        path
    };
    // correct_crate accepts only Option and stops at the first missing file. Keep
    // a pack refusal alongside it so a failed read cannot become MissingFile.
    let mut failure = None;
    let files = row
        .correct_crate(&unit.version, |file| {
            let path = path_of(file);
            match view.read_slice(&path, bump) {
                Ok(bytes) => bytes,
                Err(error) => {
                    failure = Some((path, PackReadRefused(error)));
                    None
                }
            }
        }, blaze_lex::Cpu::BASELINE, alloc)
        .map_err(|why| {
            let mut words = GuardedString::new_in(alloc);
            let formatted = match failure {
                Some((path, error)) => fmt::write(&mut words, format_args!("{}: {error}", path.as_str())),
                None => fmt::write(&mut words, format_args!("{why}")),
            };
            let why: &str = match formatted {
                Ok(()) => bump.alloc_str(&words),
                Err(_) => "failed to format the source correction error",
            };
            WorldError::Correction { package: &unit.name, version: &unit.version, why }
        })?;
    let mut predicates = 0usize;
    for (file, fixed) in files.iter() {
        predicates = predicates.checked_add(fixed.replaced.len()).ok_or(WorldError::Correction {
            package: &unit.name,
            version: &unit.version,
            why: "source correction predicate count overflow",
        })?;
        with alloc = alloc {
            corrected.push((tree, bump.alloc_str(&path_of(file)), bump.alloc_str(fixed.text.as_str())));
        }
    }
    used.push(Corrected {
        package: &unit.name,
        version: &unit.version,
        files: files.len(),
        predicates,
        decision: bump.alloc_str(&row.decision),
    });
    Ok(())
}

/// A source correction a world used (D58): named in the output.
#[derive(Clone, Copy, Debug)]
pub struct Corrected<'w> {
    pub package: &'w str,
    pub version: &'w str,
    pub files: usize,
    pub predicates: usize,
    pub decision: &'w str,
}

impl fmt::Display for Corrected<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "corrected: {} {}: {} predicates ({})", self.package, self.version, self.predicates, self.decision)
    }
}

fn push_u32(out: &mut GuardedString<'_>, mut n: u32) {
    let mut digits = [0u8; 10];
    for digit in digits.iter_mut().rev() {
        let [ones, ..] = (n % 10).to_le_bytes();
        *digit = b'0' + ones;
        n /= 10;
        if n == 0 {
            break;
        }
    }
    for digit in digits.into_iter().skip_while(|&digit| digit == 0) {
        out.push(char::from(digit));
    }
}

/// The key of what a unit given `implicit` reaches of the toolchain without naming it: its
/// std (Rust's `std` or `bstd`, whose key holds `alloc`'s and `core`'s) and `proc_macro`
/// (in the extern prelude of a proc-macro unit, and nameable by `extern crate proc_macro;`
/// on any Rust-edition unit). A toolchain change moves it, so it moves every unit's key.
pub fn implicit_key<'w, B: AsRef<[u8]>>(toolchain: &Toolchain<'w, B>, implicit: blaze_unit_graph::Implicit) -> Result<CrateItemKey, WorldError<'w>> {
    let (std, role) = match implicit.std {
        blaze_unit_graph::StdIs::Rust => (toolchain.std(), "std"),
        blaze_unit_graph::StdIs::Bstd(_) => (toolchain.bstd(), "bstd"),
    };
    let std = std.and_then(|at| toolchain.crates().get(at)).ok_or(WorldError::NoToolchainCrate { role })?;
    let pm_key = if matches!(implicit.std, blaze_unit_graph::StdIs::Rust) || implicit.proc_macro {
        let pm = toolchain
            .proc_macro()
            .and_then(|pm| toolchain.crates().get(pm))
            .ok_or(WorldError::NoToolchainCrate { role: "proc_macro" })?;
        pm.key.0.0
    } else {
        [0; 32]
    };
    let mut bytes = [0u8; 69];
    for (slot, byte) in bytes.iter_mut().zip(std.key.0.0.into_iter().chain(pm_key).chain(implicit_bytes(&implicit))) {
        *slot = byte;
    }
    Ok(CrateItemKey(ContentId::of("blaze world implicit 3", &bytes)))
}
