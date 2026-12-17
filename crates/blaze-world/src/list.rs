//! The crate list a world is made over: blaze-scope's units list
//! ([`blaze_scope::units::unit_crates`]), the one home of which units and toolchain units are
//! crates, on which side, with their edges by index (AGENTS.md rule 30). This module was the
//! second list (`held`, a walk of its own over the graph, and every proc macro kept without
//! its dependencies); it is now the layer over the one list: where each crate's files are (the
//! trees), its key, its environment and the order. A build script's record is not in it: the
//! crate's task reads it (decision D115 (B), [`crate::joined`]).
//!
//! - **Which crates.** The list's: the target-side units the workspace members reach (a path
//!   package placed in the checkout is a member, as D96 already took it), each proc macro, the
//!   toolchain's crates they need, and, for a MEMBER's proc macro, its dependency closure again
//!   on the macro side (`wasm32-wasip1`'s cfg, rule 10; [`Side::Macro`]) with that target's
//!   `core`, `alloc`, `std` and `proc_macro`. Without a `wasm32-wasip1` cut on the shelf, that
//!   proc macro is refused BY NAME as its own crate ([`World::refused`] holding
//!   [`blaze_scope::units::UnitsError::NoMacroToolchain`]): the world is still made, and the refusal is carried to
//!   whoever asks for that crate's names, never dropped (rule 20) and never answered with the
//!   host's or the target's crates instead (rule 3).
//! - **Toolchain.** The target side's toolchain crates are the opened [`Toolchain`]'s (its keys,
//!   its cfg with std's build-script atoms), matched to the list's by their unit; the macro
//!   side's are the list's, their packs read from the same shelf ([`open_list`]). Known
//!   duplicate, stated: the target side's toolchain crates are still chosen twice (here by
//!   [`Toolchain::open`], in the list by blaze-scope's `toolchain_crates`); the list's are a
//!   subset and only matched. Merging them waits on std's build-script cfg moving into the list.
//! - **Keys.** A crate's key is from content, before any file is read (rules 21, 65): the
//!   list's key (package, kind, binary, side, features), its crate name, root, implicit externs,
//!   edition, cfg (the unit's), its dependencies' keys, a member's directory (D96) and a source
//!   correction (D58). Never a build script's outputs: they are not known before the script
//!   runs, so they are a read of the crate's task (decision D115 (B)).
//!
//! Sans-IO but for [`open_list`], which reads the toolchain's manifest and packs from the
//! caller's `Shelf`.

use blaze_fetch::PackView;
use blaze_id::{ContentId, CrateItemKey};
use blaze_manifest::lock::Lock;
use blaze_build_script::guarded::{GuardedString, GuardedVec};
use blaze_own::{Alloc, BTreeMap, BTreeSet, Bump, cap::Vec};
use blaze_scope::crate_env::{BinNames, CrateEnv, EnvFacts, SeenRoot};
use blaze_scope::graph::{CrateId, Sysroot};
use blaze_scope::resolve::CrateInput;
use blaze_scope::units::{Member, Origin as ListOrigin, RefusedCrate, UnitCrate, UnitCrates, unit_crates};
use blaze_toolchain::{Shelf, ToolchainId, ToolchainView};
use blaze_unit_graph::{SourceError, StdIs, Unit, UnitGraph, UnitKind};

use crate::{
    Corrected, Crate, Needs, Origin, PackOrigin, Packages, Place, Script, Texts, Toolchain, Tree, World, WorldError, correct_pack, implicit_bytes, implicit_key,
    index, join, push_u32,
};

#[cfg(test)]
#[path = "list_tests.rs"]
pub(crate) mod tests;

/// Which side a crate is built for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Side {
    /// The target's (the program's crates and the toolchain's for its triple).
    Target,
    /// A member proc macro's (D89 (a)): built for `wasm32-wasip1` and run in Wasmtime (rule 10).
    Macro,
}

/// The crate list of a graph and the toolchain crates it needs, opened from the shelf: what
/// [`world`] is made over. Pass the same graph to [`world`], [`world_from_list`] and
/// [`script_world`]. The unit indices and edition checks belong to that graph.
pub struct Listed<'w, B> {
    /// The one crate list (blaze-scope's units list).
    pub list: UnitCrates<'w>,
    /// The target side's toolchain crates, with packs retained on eager opens.
    pub toolchain: Toolchain<'w, B>,
    manifest: ListedManifest<'w, B>,
}

// Keep teardown on the private manifest so callers can still move either public field.
struct ListedManifest<'w, B> {
    triple: &'w str,
    side_packs: crate::Scoped<'w, SidePack<'w, B>>,
}

/// Light opens retain the manifest identity even when the pack stays on the shelf.
struct SidePack<'w, B> {
    at: usize,
    version: &'w str,
    digest: [u8; 32],
    kind: blaze_fetch::pack::Kind,
    bytes: Option<B>,
}

impl<'w, B: AsRef<[u8]>> Listed<'w, B> {
    /// The macro-side pack and its manifest version and expected shelf digest.
    fn side_pack(&self, at: usize) -> Option<(&[u8], &'w str, [u8; 32])> {
        let row = self.side_manifest(at)?;
        Some((row.bytes.as_ref()?.as_ref(), row.version, row.digest))
    }

    fn side_manifest(&self, at: usize) -> Option<&SidePack<'w, B>> {
        let packs = &self.manifest.side_packs;
        let Ok(i) = packs.binary_search_by_key(&at, |row| row.at) else { return None };
        packs.get(i)
    }
}

/// A shelf's `AsRef` can return different bytes on each borrow. Bind the manifest
/// footer and the content hash to the exact slice retained by the view.
fn shelf_pack<'w>(bytes: &'w [u8], digest: [u8; 32], krate: &'w str) -> Result<PackView<'w>, WorldError<'w>> {
    if !bytes.ends_with(&digest) {
        return Err(WorldError::Pack { krate, cause: blaze_fetch::PackRefused::Digest });
    }
    PackView::open(bytes).map_err(|cause| WorldError::Pack { krate, cause })
}

/// Opens toolchain `id` on `shelf` for `triple`, makes `graph`'s crate list over it
/// ([`crate_list`]), then reads the packs the list needs: the target side's through
/// [`Toolchain::open`] (by the list's [`needs`]), the macro side's by each crate's row.
pub fn open_list<'w, S: Shelf, P: Packages<'w>>(
    shelf: &mut S,
    id: ToolchainId,
    triple: &'w str,
    graph: &'w UnitGraph<'w>,
    lock: &'w Lock<'w>,
    packages: &mut P,
    alloc: Bump<'w>,
) -> Result<Listed<'w, S::Bytes>, WorldError<'w>>
where
    S::Bytes: AsRef<[u8]>,
{
    open_list_inner(shelf, id, triple, graph, lock, packages, true, alloc)
}

/// Opens toolchain `id`'s manifest on `shelf` and makes `graph`'s crate list without reading
/// or hashing any toolchain pack from the shelf. Paired with [`world_from_list`] so incremental
/// `Names` runs do not stat, read, or BLAKE3-hash unused toolchain packs.
pub fn open_list_light<'w, S: Shelf, P: Packages<'w>>(
    shelf: &mut S,
    id: ToolchainId,
    triple: &'w str,
    graph: &'w UnitGraph<'w>,
    lock: &'w Lock<'w>,
    packages: &mut P,
    alloc: Bump<'w>,
) -> Result<Listed<'w, S::Bytes>, WorldError<'w>>
where
    S::Bytes: AsRef<[u8]>,
{
    open_list_inner(shelf, id, triple, graph, lock, packages, false, alloc)
}

#[expect(clippy::too_many_arguments, reason = "shared open_list implementation for eager and manifest-only modes")]
fn open_list_inner<'w, S: Shelf, P: Packages<'w>>(
    shelf: &mut S,
    id: ToolchainId,
    triple: &'w str,
    graph: &'w UnitGraph<'w>,
    lock: &'w Lock<'w>,
    packages: &mut P,
    load_packs: bool,
    alloc: Bump<'w>,
) -> Result<Listed<'w, S::Bytes>, WorldError<'w>>
where
    S::Bytes: AsRef<[u8]>,
{
    let bump = alloc;
    let alloc = bump.alloc();
    let manifest = blaze_toolchain::shelf::open_manifest(shelf, id).map_err(WorldError::Toolchain)?;
    // The manifest is small (rows, no packs): copied into `bump` so the list may borrow it.
    let bytes: &'w [u8] = bump.alloc_slice_copy(manifest.as_ref());
    let view = crate::manifest_view(bytes, id, &*shelf)?;
    let list = crate_list(graph, lock, view, triple, packages, alloc)?;
    let toolchain = if load_packs {
        Toolchain::open(shelf, id, triple, needs(&list), bump)?
    } else {
        Toolchain::open_manifest_only(shelf, id, triple, needs(&list), bump)?
    };
    let mut manifest = ListedManifest { triple, side_packs: crate::Scoped::new(Vec::new(), alloc) };
    for (at, c) in list.crates.iter().enumerate().skip(list.macro_from) {
        if let ListOrigin::Toolchain { krate, .. } = c.origin {
            let row = view.krate(krate);
            let pack = if load_packs {
                Some(blaze_toolchain::shelf::open_pack(shelf, id, &row).map_err(WorldError::Toolchain)?)
            } else {
                None
            };
            let kind = blaze_toolchain::record::source_pack_kind(row.pack_kind)
                .ok_or(WorldError::ToolchainCrateNotOpened { krate: c.name })?;
            with alloc = alloc {
                manifest.side_packs.push(SidePack { at, version: row.version, digest: row.pack, kind, bytes: pack });
            }
        }
    }
    Ok(Listed { list, toolchain, manifest })
}

fn is_path_package(package: &blaze_manifest::lock::LockPackage<'_>) -> bool {
    matches!(package.source, blaze_manifest::lock::LockSource::Path)
}

struct Membership<'w> {
    asked: BTreeSet<u32, Alloc<'w>>,
    members: Vec<Member<'w>>,
}

impl Drop for Membership<'_> {
    fn drop(&mut self) {
        with alloc = *self.asked.allocator() { self.members.clear_and_free(); }
    }
}

/// `graph`'s crate list: blaze-scope's units list, with every path package the graph reaches
/// that `packages` places in the checkout as a member at its directory (the root it sees,
/// D96 (3)); a package placed as a pack is a dependency.
pub fn crate_list<'w, P: Packages<'w>>(
    graph: &'w UnitGraph<'w>,
    lock: &'w Lock<'w>,
    view: ToolchainView<'w>,
    triple: &'w str,
    packages: &mut P,
    alloc: Alloc<'w>,
) -> Result<UnitCrates<'w>, WorldError<'w>> {
    let mut membership = Membership { asked: BTreeSet::new_in(alloc), members: Vec::new() };
    for unit in graph.units.iter() {
        // Decoded graphs bypass manifest layout. Check every unit before filtering by
        // source or package, while the full edition and build-script edges are available.
        if unit.edition.forbids_scripts_and_proc_macros() {
            if unit.build_script.is_some() || unit.kind == UnitKind::BuildScript {
                return Err(WorldError::BlazeEditionBuildScript { package: unit.name.as_str() });
            }
            if unit.kind == UnitKind::ProcMacro {
                return Err(WorldError::BlazeEditionProcMacro { package: unit.name.as_str() });
            }
        }
        let package = lock.packages.get(unit.package.index()).ok_or(WorldError::SourceRecord { package: &unit.name })?;
        // The scope walk indexes the graph by each dependency's unit.
        if unit.deps.iter().any(|dep| dep.unit.index() >= graph.units.len()) {
            return Err(missing_unit(&unit.crate_name, "graph dependency", unit.for_host));
        }
        if !is_path_package(package) || !membership.asked.insert(unit.package.0) {
            continue;
        }
        match packages.place(unit.package)? {
            Place::Checkout { dir } => {
                let member = Member::new(unit.package, dir).map_err(|error| WorldError::MemberDir { package: &unit.name, error })?;
                with alloc = alloc { membership.members.push(member); }
            }
            Place::Path { .. } | Place::Pack { .. } => {}
        }
    }
    let mut list = unit_crates(graph, lock, &membership.members, view, triple, alloc).map_err(WorldError::Units)?;
    for c in list.crates.iter_mut() {
        // Scope also gives a proc macro's library test harness Rust's prelude.
        // Check its own graph edition, and shelf rows on the macro side that
        // never pass through the target Toolchain::open.
        if c.implicit.proc_macro {
            match c.origin {
                ListOrigin::Unit(id) => {
                    let unit = graph.units.get(id.index()).ok_or_else(|| missing_unit(c.name, "proc macro", true))?;
                    if unit.edition.forbids_scripts_and_proc_macros() {
                        return Err(WorldError::BlazeEditionProcMacro { package: unit.name.as_str() });
                    }
                }
                ListOrigin::Toolchain { krate, .. } => {
                    let row = view.krate(krate);
                    crate::toolchain::validate_proc_macro_edition(row.edition, || row.name)?;
                }
            }
        }
        c.deps.sort_unstable();
        c.cfg.sort_unstable();
    }
    Ok(list)
}

/// The roles the list's own crates need of the target's toolchain beyond core and alloc: Rust's
/// std for a crate given it, bstd for a blaze-edition crate, and `proc_macro` for a proc macro
/// (a dependency's names the target's). The toolchain crates' needs are their rows' edges
/// (blaze-scope units.rs `toolchain_crates` seeds the same: `rust_std`, `blaze`).
pub fn needs(list: &UnitCrates<'_>) -> Needs {
    let mut n = Needs {
        std: false,
        bstd: false,
        proc_macro: false,
        test: list.crates.iter().take(list.toolchain).any(|c| c.name == "test"),
    };
    for c in list.crates.iter().filter(|c| matches!(c.origin, ListOrigin::Unit(_))) {
        let rust_std = matches!(c.implicit.std, StdIs::Rust);
        n.std |= rust_std;
        n.bstd |= matches!(c.implicit.std, StdIs::Bstd(_));
        n.proc_macro |= rust_std || c.implicit.proc_macro;
    }
    n
}

/// Two units placed under one crate key, `first` and `second` (each its crate name and
/// [`Script`]), read one build-script run, or the world is refused naming both
/// ([`WorldError::ScriptClash`]): one crate key, two runs would be two values under one key
/// (rule 21).
pub(crate) fn one_script<'w>(first: (&'w str, Script), second: (&'w str, Script)) -> Result<(), WorldError<'w>> {
    if first.1 == second.1 {
        return Ok(());
    }
    Err(WorldError::ScriptClash { first: first.0, second: second.0 })
}

/// Mirror blaze_proc_macro::script_unit::served without scanning
/// the graph for each crate. The first library or proc macro wins over a harness.
fn served_units<'w>(graph: &'w UnitGraph<'w>, alloc: Alloc<'w>) -> BTreeMap<u32, &'w Unit<'w>, Alloc<'w>> {
    let mut served: BTreeMap<u32, &'w Unit<'w>, Alloc<'w>> = BTreeMap::new_in(alloc);
    for unit in graph.units.iter() {
        if let Some(script) = unit.build_script {
            let replace = match served.get(&script.0) {
                None => true,
                Some(first) => !matches!(first.kind, UnitKind::Lib | UnitKind::ProcMacro)
                    && matches!(unit.kind, UnitKind::Lib | UnitKind::ProcMacro),
            };
            if replace {
                served.insert(script.0, unit);
            }
        }
    }
    served
}

fn missing_unit<'w>(krate: &'w str, kind: &'static str, for_host: bool) -> WorldError<'w> {
    WorldError::Units(blaze_scope::units::UnitsError::DependencyNotKept {
        krate, kind: "listed crate", dep: krate, dep_kind: kind, dep_for_host: for_host,
    })
}

fn world_index<'w>(at: usize, what: &'static str) -> Result<u32, WorldError<'w>> {
    u32::try_from(at).map_err(|_| missing_unit(what, "index exceeding u32", false))
}

fn world_sysroot<'w, B: AsRef<[u8]>>(toolchain: &Toolchain<'w, B>) -> Result<Sysroot, WorldError<'w>> {
    let role = |i: Option<usize>| i.map(|i| world_index(i, "sysroot").map(CrateId)).transpose();
    Ok(Sysroot {
        core: role(toolchain.core())?,
        alloc: role(toolchain.alloc())?,
        std: role(toolchain.std())?,
        proc_macro: role(toolchain.proc_macro())?,
        bstd: role(toolchain.bstd())?,
    })
}

fn served_subject<'w>(
    graph: &'w UnitGraph<'w>,
    served: &BTreeMap<u32, &'w Unit<'w>, Alloc<'w>>,
    script: blaze_unit_graph::UnitId,
    unit: &'w Unit<'w>,
    side: Side,
    alloc: Alloc<'w>,
) -> Result<(ContentId, bool), WorldError<'w>> {
    let missing = || missing_unit(unit.crate_name.as_str(), "build script", true);
    let run = graph.units.get(script.index()).ok_or_else(missing)?;
    if run.kind != UnitKind::BuildScript {
        return Err(missing());
    }
    let owner = served.get(&script.0).copied().ok_or_else(missing)?;
    if owner.package != unit.package || run.package != unit.package {
        return Err(WorldError::ScriptClash { first: run.crate_name.as_str(), second: unit.crate_name.as_str() });
    }
    let mut features = crate::Scoped::new(Vec::new(), alloc);
    with alloc = alloc { features.extend_from_iter(owner.features.iter().map(|feature| feature.as_str())); }
    let subject = crate::script_subject(owner.name.as_str(), owner.version.as_str(), side, &features, alloc);
    Ok((subject, core::ptr::eq(owner, unit)))
}

/// The script protocol names a run by package name, version, side and features.
/// Two distinct lock entries must never share such a run.
fn claim_script<'w>(
    subjects: &mut BTreeMap<[u8; 32], (u32, &'w str), Alloc<'w>>,
    subject: ContentId,
    package: blaze_manifest::lock::LockId,
    name: &'w str,
) -> Result<bool, WorldError<'w>> {
    match subjects.get(&subject.0) {
        Some(&(first, krate)) if first != package.0 => Err(WorldError::ScriptClash { first: krate, second: name }),
        Some(_) => Ok(false),
        None => {
            subjects.insert(subject.0, (package.0, name));
            Ok(true)
        }
    }
}

/// One crate of the list past the target's toolchain crates, keyed, before its place is known.
struct Pending<'w> {
    /// Its index in the list (the first with this key).
    at: usize,
    key: CrateItemKey,
    cfg: &'w [(&'w str, Option<&'w str>)],
    script: Script,
    bin_exes: BinNames<'w>,
    side: Side,
    /// How many units of the graph are this crate (0 for a macro-side toolchain crate).
    units: u32,
}

const FOUNDATIONAL_PROVIDERS: [(&str, &str); 3] = [
    ("blaze-own", "blaze_own"),
    ("blaze-machine", "blaze_machine"),
    ("blaze-std", "bstd"),
];

/// Check uniqueness before compatibility so a version or cfg mismatch cannot
/// hide a second shelf definition.
fn sysroot_provider(
    tc: &[crate::ToolchainCrate<'_>],
    unit: &Unit<'_>,
    c: &UnitCrate<'_>,
    side: Side,
    cfg: &[(&str, Option<&str>)],
) -> Option<usize> {
    if side != Side::Target || unit.kind != UnitKind::Lib || unit.build_script.is_some()
        || !FOUNDATIONAL_PROVIDERS.contains(&(unit.name.as_str(), c.name))
    {
        return None;
    }
    let mut candidates = tc.iter().enumerate().filter(|(_, row)| row.name == c.name && !row.proc_macro);
    let (at, row) = candidates.next()?;
    if candidates.next().is_some() || row.edition != c.edition || row.implicit != c.implicit
        || row.version != unit.version.as_str()
        || !c.features.iter().all(|feature| row.features.binary_search(feature).is_ok())
        || !cfg.iter().filter(|atom| atom.0 != "feature").eq(row.cfg.iter().filter(|atom| atom.0 != "feature"))
    {
        return None;
    }
    Some(at)
}

#[derive(Clone, Copy)]
enum Placed {
    Toolchain(u32),
    Pending(u32),
}

#[cfg(all(target_pointer_width = "64", not(mblaze)))]
const _: () = assert!(core::mem::size_of::<Option<Placed>>() == 8);

/// Keyed crate order produced from `listed`, shared by [`world`] and [`world_from_list`].
struct Keyed<'w> {
    crate_of: Vec<Option<Placed>>,
    pending: Vec<Pending<'w>>,
    order: Vec<u32>,
    rank: Vec<u32>,
    early: BTreeMap<u32, Place<'w>, Alloc<'w>>,
    corrections: blaze_fetch::correct::Table<Alloc<'w>>,
}

impl Drop for Keyed<'_> {
    fn drop(&mut self) {
        let alloc = *self.early.allocator();
        let _rank = crate::Scoped::take(&mut self.rank, alloc);
        let _order = crate::Scoped::take(&mut self.order, alloc);
        let _pending = crate::Scoped::take(&mut self.pending, alloc);
        let _crate_of = crate::Scoped::take(&mut self.crate_of, alloc);
    }
}

// Scratch ends before the keyed rows are handed to the world builder.
struct KeyWork<'w> {
    alloc: Alloc<'w>,
    waiting: Vec<u32>,
    dependents: Vec<Vec<u32>>,
    ready: Vec<u32>,
    deps: Vec<(&'w str, CrateItemKey)>,
    cfg_atoms: Vec<(&'w str, Option<&'w str>)>,
    key_bytes: Vec<u8>,
}

struct DependentsGuard<'a>(Vec<Vec<u32>>, Alloc<'a>);

impl Drop for DependentsGuard<'_> {
    fn drop(&mut self) {
        // The vector guards both the remaining edges and its backing allocation.
        blaze_own::replace_linear(&mut self.0, Vec::new()).drop_with_alloc_elems(self.1);
    }
}

impl Drop for KeyWork<'_> {
    fn drop(&mut self) {
        let alloc = self.alloc;
        let _key_bytes = crate::Scoped::take(&mut self.key_bytes, alloc);
        let _cfg_atoms = crate::Scoped::take(&mut self.cfg_atoms, alloc);
        let _deps = crate::Scoped::take(&mut self.deps, alloc);
        let _ready = crate::Scoped::take(&mut self.ready, alloc);
        let _dependents = DependentsGuard(blaze_own::replace_linear(&mut self.dependents, Vec::new()), alloc);
        let _waiting = crate::Scoped::take(&mut self.waiting, alloc);
    }
}

fn key_list<'w, P: Packages<'w>, B: AsRef<[u8]>>(
    graph: &'w UnitGraph<'w>,
    lock: &'w Lock<'w>,
    listed: &'w Listed<'w, B>,
    packages: &mut P,
    bump: Bump<'w>,
) -> Result<Keyed<'w>, WorldError<'w>> using alloc: Alloc<'w> {
    let list = &listed.list;
    let toolchain = &listed.toolchain;
    let units = &graph.units;
    let corrections = blaze_fetch::correct::Table::checked_in(alloc);
    let tc = toolchain.crates();
    let n = list.crates.len();
    let first = list.toolchain;
    if first > list.macro_from || list.macro_from > n {
        return Err(missing_unit("crate list", "side boundary", false));
    }
    let crate_count = world_index(n, "crate list")?;

    let mut opened_by_unit = BTreeMap::new_in(alloc);
    for (at, row) in tc.iter().enumerate() {
        opened_by_unit.insert(row.unit, at);
    }
    let mut result = Keyed {
        crate_of: Vec::with_capacity(n), pending: Vec::new(), order: Vec::new(), rank: Vec::new(),
        early: BTreeMap::new_in(alloc), corrections,
    };
    let Keyed { crate_of, pending, order, rank, early, corrections } = &mut result;
    for c in list.crates.iter().take(first) {
        let not_opened = WorldError::ToolchainCrateNotOpened { krate: c.name };
        let ListOrigin::Toolchain { unit, .. } = c.origin else { return Err(not_opened) };
        let &at = opened_by_unit.get(&unit).ok_or(not_opened)?;
        crate_of.push(Some(Placed::Toolchain(world_index(at, "toolchain")?)));
    }

    let mut work = KeyWork {
        alloc, waiting: Vec::new(), dependents: Vec::new(), ready: Vec::new(),
        deps: Vec::new(), cfg_atoms: Vec::new(), key_bytes: Vec::new(),
    };
    let KeyWork { waiting, dependents, ready, deps, cfg_atoms, key_bytes, .. } = &mut work;
    waiting.reserve_exact(n);
    dependents.reserve_exact(n);
    for _ in 0..n {
        dependents.push(Vec::new());
    }
    for (at, c) in (0..crate_count).zip(list.crates.iter()) {
        let mut count = 0;
        if index(at) >= first {
            for &(_, d) in c.deps.iter() {
                if d >= first {
                    dependents.get_mut(d).ok_or_else(|| missing_unit(c.name, "dependency", false))?.push(at);
                    count += 1;
                }
            }
            if count == 0 {
                ready.push(at);
            }
        }
        waiting.push(world_index(count, "dependency count")?);
    }
    ready.reverse();

    crate_of.resize(n, None);
    let mut by_key: BTreeMap<[u8; 32], u32, Alloc<'w>> = BTreeMap::new_in(alloc);
    let served = served_units(graph, alloc);
    let mut subjects = BTreeMap::new_in(alloc);
    let mut keyed = 0usize;
    while let Some(at) = ready.pop() {
        let at = index(at);
        let c = list.crates.get(at).ok_or_else(|| missing_unit("crate list", "ready crate", false))?;
        let side = if list.macro_side(at) { Side::Macro } else { Side::Target };
        let missing = || missing_unit(c.name, "pending crate", side == Side::Macro);
        // Both placements release the same edges. No dependent can pop until
        // this iteration publishes its placement or returns an error.
        keyed += 1;
        for &d in dependents.get(at).ok_or_else(missing)?.iter() {
            let remaining = waiting.get_mut(index(d)).ok_or_else(missing)?;
            *remaining = remaining.checked_sub(1).ok_or_else(|| missing_unit(c.name, "dependency count", side == Side::Macro))?;
            if *remaining == 0 {
                ready.push(d);
            }
        }
        deps.clear();
        for &(name, d) in c.deps.iter() {
            // The placement identifies the canonical key, including shared providers.
            let absent = || missing_unit(c.name, "dependency", side == Side::Macro);
            let dep = crate_of.get(d).copied().ok_or_else(absent)?;
            let key = match dep.ok_or(WorldError::Cycle { krate: c.name })? {
                Placed::Toolchain(i) => tc.get(index(i)).ok_or_else(absent)?.key,
                Placed::Pending(i) => pending.get(index(i)).ok_or_else(absent)?.key,
            };
            deps.push((name, key));
        }
        deps.sort_unstable_by_key(|(name, key)| (*name, key.0.0));
        deps.dedup();
        let is_unit = matches!(c.origin, ListOrigin::Unit(_));
        key_bytes.clear();
        let mut bin_exes = BinNames::NONE;
        cfg_atoms.clear();
        cfg_atoms.extend_from_slice(&c.cfg);
        cfg_atoms.sort_unstable();
        cfg_atoms.dedup();
        let cfg: &'w [(&'w str, Option<&'w str>)] = bump.alloc_slice_copy(cfg_atoms);
        let (key, script) = match c.origin {
            ListOrigin::Unit(id) => {
                let unit = units.get(id.index()).ok_or_else(|| missing_unit(c.name, "graph", side == Side::Macro))?;
                let script = match unit.build_script {
                    Some(script) => {
                        let (subject, _) = served_subject(graph, &served, script, unit, side, alloc)?;
                        claim_script(&mut subjects, subject, unit.package, c.name)?;
                        Script::Read { subject }
                    }
                    None => Script::None,
                };
                let package = lock.packages.get(unit.package.index()).ok_or(WorldError::SourceRecord { package: &unit.name })?;
                // Only path sources can be checkout members. Key fetched units without opening packs.
                let is_path_source = is_path_package(package);
                let member = if is_path_source {
                    let place = match early.get(&unit.package.0) {
                        Some(&place) => place,
                        None => {
                            let place = packages.place(unit.package)?;
                            early.insert(unit.package.0, place);
                            place
                        }
                    };
                    match place {
                        Place::Checkout { dir } => Some((true, dir)),
                        Place::Path { dir } => {
                            // External path packages still live under tree 0.
                            SeenRoot::member(dir).map_err(|error| WorldError::MemberDir { package: &unit.name, error })?;
                            Some((false, dir))
                        }
                        Place::Pack { .. } => None,
                    }
                } else {
                    None
                };
                let is_member = matches!(member, Some((true, _)));
                if !is_member {
                    if let Some(provider) = sysroot_provider(tc, unit, c, side, cfg) {
                        *crate_of.get_mut(at).ok_or_else(missing)? = Some(Placed::Toolchain(world_index(provider, "toolchain")?));
                        continue;
                    }
                }
                let implicit_extern = implicit_key(toolchain, c.implicit)?;
                let triple = match side {
                    Side::Target => listed.manifest.triple,
                    Side::Macro => blaze_scope::units::MACRO_TARGET,
                };
                put(key_bytes, triple.as_bytes());
                put(key_bytes, &[u8::from(side == Side::Macro), u8::from(unit.build_script.is_some())]);
                if let Script::Read { subject } = script {
                    put(key_bytes, b"\0script subject");
                    put(key_bytes, &subject.0);
                }
                let meta = graph.meta_of(unit.package);
                put(key_bytes, &[u8::from(meta.is_some())]);
                if let Some(meta) = meta {
                    for value in meta.values() {
                        put(key_bytes, value.as_bytes());
                    }
                }
                if matches!(unit.kind, UnitKind::IntegrationTest(_) | UnitKind::Bench(_)) {
                    bin_exes = list.package_bins(unit.package, c.name).map_err(WorldError::Env)?;
                }
                put(key_bytes, bin_exes.joined().as_bytes());
                let parts = UnitKeyParts { cfg, deps, implicit_extern, member };
                let key = unit_crate_key(c, unit, package, &parts, corrections, key_bytes);
                (key, script)
            }
            ListOrigin::Toolchain { .. } => (side_toolchain_key(c, cfg, deps, key_bytes)?, Script::None),
        };
        let placed = match by_key.get(&key.0.0) {
            Some(&p) => {
                let first = pending.get_mut(index(p)).ok_or_else(missing)?;
                let original = list.crates.get(first.at).ok_or_else(missing)?;
                one_script((original.name, first.script), (c.name, script))?;
                first.units = first.units.checked_add(u32::from(is_unit))
                    .ok_or_else(|| missing_unit(c.name, "unit count exceeding u32", side == Side::Macro))?;
                p
            }
            None => {
                let p = world_index(pending.len(), "pending crate")?;
                by_key.insert(key.0.0, p);
                pending.push(Pending { at, key, cfg, script, bin_exes, side, units: u32::from(is_unit) });
                p
            }
        };
        *crate_of.get_mut(at).ok_or_else(missing)? = Some(Placed::Pending(placed));
    }
    if keyed != n - first {
        let (stuck, _) = list.crates.iter().zip(crate_of.iter()).skip(first).find(|(_, place)| place.is_none())
            .ok_or_else(|| missing_unit("crate list", "unkeyed crate", false))?;
        return Err(WorldError::Cycle { krate: stuck.name });
    }

    order.reserve_exact(pending.len());
    let pending_count = world_index(pending.len(), "pending crate count")?;
    // One entry per pending crate, already ordered by its full key.
    order.extend_from_iter(by_key.values().copied());
    rank.resize(pending.len(), 0);
    for (at, p) in (0..pending_count).zip(order.iter()) {
        *rank.get_mut(index(*p)).ok_or_else(|| missing_unit("crate list", "pending rank", false))? = at;
    }
    Ok(result)
}

/// The names library's inputs for every crate of `listed`'s list: see the module's
/// documentation.
pub fn world<'w, P: Packages<'w>, B: AsRef<[u8]>>(
    graph: &'w UnitGraph<'w>,
    lock: &'w Lock<'w>,
    listed: &'w Listed<'w, B>,
    packages: &mut P,
    checkout: &'w dyn Tree,
    alloc: Bump<'w>,
) -> Result<World<'w>, WorldError<'w>> {
    let bump = alloc;
    with alloc = bump.alloc() { world_inner(graph, lock, listed, None, packages, checkout, bump) }
}

/// Builds a [`World`] from `listed` (opened via [`open_list_light`] with zero pack opens) and an
/// existing standing [`crate::crate_list::CrateList`]: computes every crate's key, order, cfg,
/// deps, script, environment and sysroot identically to [`world`], taking non-member tree paths
/// and source corrections from `stored_list` without stat-ing, mapping, or hashing any fetched or
/// toolchain pack. `World::texts.packs()` is left empty; callers open packs lazily on demand.
#[expect(clippy::too_many_arguments, reason = "mirrors world() plus the standing CrateList for lazy pack resolution")]
pub fn world_from_list<'w, P: Packages<'w>, B: AsRef<[u8]>>(
    graph: &'w UnitGraph<'w>,
    lock: &'w Lock<'w>,
    listed: &'w Listed<'w, B>,
    stored_list: &crate::crate_list::CrateList<'w>,
    packages: &mut P,
    checkout: &'w dyn Tree,
    alloc: Bump<'w>,
) -> Result<World<'w>, WorldError<'w>> {
    let bump = alloc;
    with alloc = bump.alloc() { world_inner(graph, lock, listed, Some(stored_list), packages, checkout, bump) }
}

struct WorldWork<'w> {
    alloc: Alloc<'w>,
    packs: Vec<PackView<'w>>,
    origins: Vec<PackOrigin>,
    deps: Vec<(&'w str, usize)>,
    envs: Vec<CrateEnv<'w>>,
    corrected: Vec<(u32, &'w str, &'w str)>,
}

impl<'w> WorldWork<'w> {
    fn new(alloc: Alloc<'w>) -> Self {
        Self {
            alloc, packs: Vec::new(), origins: Vec::new(), deps: Vec::new(),
            envs: Vec::new(), corrected: Vec::new(),
        }
    }
}

impl Drop for WorldWork<'_> {
    fn drop(&mut self) {
        let alloc = self.alloc;
        let _corrected = crate::Scoped::take(&mut self.corrected, alloc);
        let _envs = crate::Scoped::take(&mut self.envs, alloc);
        let _deps = crate::Scoped::take(&mut self.deps, alloc);
        let _origins = crate::Scoped::take(&mut self.origins, alloc);
        let _packs = crate::Scoped::take(&mut self.packs, alloc);
    }
}

#[expect(clippy::too_many_arguments, reason = "shared world builder for eager and lazy standing-list modes")]
fn world_inner<'w, P: Packages<'w>, B: AsRef<[u8]>>(
    graph: &'w UnitGraph<'w>,
    lock: &'w Lock<'w>,
    listed: &'w Listed<'w, B>,
    stored_list: Option<&crate::crate_list::CrateList<'w>>,
    packages: &mut P,
    checkout: &'w dyn Tree,
    bump: Bump<'w>,
) -> Result<World<'w>, WorldError<'w>> using alloc: Alloc<'w> {
    let list = &listed.list;
    let toolchain = &listed.toolchain;
    let units = &graph.units;
    let keyed = key_list(graph, lock, listed, packages, bump)?;
    let Keyed { crate_of, pending, order, rank, early, corrections } = &keyed;
    let mut used: GuardedVec<'w, Corrected<'w>> = GuardedVec::new();
    let tc = toolchain.crates();
    let t = world_index(tc.len(), "toolchain")?;
    // This bounds every t + rank below, including one-based pack indices.
    let count = tc.len().checked_add(pending.len()).ok_or_else(|| missing_unit("world", "crate count", false))?;
    world_index(count, "world crate count")?;
    let sysroot = world_sysroot(toolchain)?;
    let first = list.toolchain;
    let world_at = |d: usize| -> Option<u32> {
        match crate_of.get(d).copied().flatten()? {
            Placed::Toolchain(at) => Some(at),
            Placed::Pending(p) => t.checked_add(*rank.get(index(p))?),
        }
    };

    // The trees: the toolchain's packs (1..=t), then each fetched package's record and each
    // macro-side toolchain pack in the order its first crate is placed. Under `stored_list`
    // (lazy mode), packs are left empty and opened on demand by callers.
    let mut work = WorldWork::new(alloc);
    let WorldWork { packs, origins, deps, envs, corrected, .. } = &mut work;
    if let Some(stored) = stored_list {
        // Target rows are in manifest order. Their paths include the one-based
        // tree index, so bind both paths and that tree to this manifest before
        // interpreting any correction in the stored tree namespace.
        for (at, c) in tc.iter().enumerate() {
            if stored.find(c.key) != Some(at)
                || stored.root(at) != c.root
                || stored.shown_from(at) != c.shown_from
                || stored.tree(at + 1).map(|tree| (tree.origin, tree.kind))
                    != Some((PackOrigin::Shelf { digest: c.pack_digest }, c.pack_kind))
            {
                return Err(WorldError::ToolchainCrateNotOpened { krate: c.name });
            }
        }
        corrected.extend_from_iter(stored.corrected());
    } else {
        packs.reserve_exact(tc.len());
        origins.reserve_exact(tc.len());
        for c in tc {
            let bytes = toolchain.opened_pack(c).ok_or(WorldError::ToolchainCrateNotOpened { krate: c.name })?;
            packs.push(shelf_pack(bytes, c.pack_digest, c.name)?);
            origins.push(PackOrigin::Shelf { digest: c.pack_digest });
        }
    }
    // The lock's fetch plan, made at the first fetched package placed: which record holds it.
    let mut fetch_plan = None;
    // Each package placed: its tree, its dir there, and the root its crates see.
    let mut placed: BTreeMap<u32, (u32, &'w str, SeenRoot<'w>), Alloc<'w>> = BTreeMap::new_in(alloc);

    let mut crates: GuardedVec<'w, Crate<'w>> = GuardedVec::with_capacity(count);
    envs.reserve_exact(count);
    for c in tc.iter() {
        // A toolchain crate is a dependency: it sees `/package` (D96); it has no lock entry.
        let facts = EnvFacts {
            crate_name: c.name,
            package: None,
            bin: None,
            seen: SeenRoot::Package,
            read_folder: c.shown_from,
            build_script: false,
            script: None,
            test_or_bench: false,
            bin_exes: blaze_scope::crate_env::BinNames::NONE,
            meta: None,
        };
        envs.push(CrateEnv::of(facts, alloc).map_err(WorldError::Env)?);
        crates.push(Crate {
            input: CrateInput {
                name: c.name,
                key: c.key,
                edition: c.edition,
                implicit: c.implicit,
                root: c.root,
                shown_from: c.shown_from,
                features: c.features,
                deps: c.deps,
                cfg: c.cfg,
                script: None,
            },
            origin: Origin::Toolchain(c.unit),
            units: 0,
            script: Script::None,
            proc_macro: c.proc_macro,
            member: false,
            package: c.name,
            version: c.version,
            side: Side::Target,
        });
    }
    for &p in order.iter() {
        let pend = pending.get(index(p)).ok_or_else(|| missing_unit("crate list", "pending crate", false))?;
        let c = list.crates.get(pend.at).ok_or_else(|| missing_unit("crate list", "listed crate", pend.side == Side::Macro))?;
        let (root, shown_from, facts, origin, proc_macro, is_member, package, version) = match c.origin {
            ListOrigin::Unit(id) => {
                let unit = units.get(id.index()).ok_or_else(|| missing_unit(c.name, "graph", pend.side == Side::Macro))?;
                let package = lock.packages.get(unit.package.index()).ok_or(WorldError::SourceRecord { package: &unit.name })?;
                let (root, shown_from, seen, is_member): (&'w str, &'w str, SeenRoot<'w>, bool) = if let Some(stored) = stored_list {
                    match early.get(&unit.package.0) {
                        Some(Place::Checkout { dir }) => {
                            let shown = join("/0/", dir);
                            let root: &'w str = bump.alloc_str(&join(&shown, &unit.root));
                            let mut shown_from = shown;
                            if !shown_from.ends_with('/') {
                                shown_from.push_str("/");
                            }
                            let seen = SeenRoot::member(dir).map_err(|error| WorldError::MemberDir { package: &unit.name, error })?;
                            (root, bump.alloc_str(&shown_from), seen, true)
                        }
                        Some(Place::Path { dir }) => {
                            let shown = join("/0/", dir);
                            let root: &'w str = bump.alloc_str(&join(&shown, &unit.root));
                            let mut shown_from = shown;
                            if !shown_from.ends_with('/') {
                                shown_from.push_str("/");
                            }
                            (root, bump.alloc_str(&shown_from), SeenRoot::Package, false)
                        }
                        Some(Place::Pack { .. }) | None => {
                            let missing = || WorldError::SourceRecord { package: &unit.name };
                            let row = stored.find(pend.key).ok_or_else(missing)?;
                            let (key, kind, _) = planned_source(&mut fetch_plan, lock, unit.package, &unit.name, alloc)?;
                            let dir = stored_pack_dir(stored, row, PackOrigin::Source { key }, kind, &unit.root).ok_or_else(missing)?;
                            let seen = blaze_scope::crate_env::fetched_seen(&package.source, dir)
                                .map_err(|error| WorldError::RepoDir { package: &unit.name, error })?;
                            if stored.env_facts(row).seen != seen {
                                return Err(missing());
                            }
                            (stored.root(row), stored.shown_from(row), seen, false)
                        }
                    }
                } else {
                    let (tree, dir, seen) = match placed.get(&unit.package.0) {
                        Some(&it) => it,
                        None => {
                            let place = if !is_path_package(package) {
                                let place @ Place::Pack { .. } = packages.place(unit.package)? else {
                                    return Err(WorldError::SourceRecord { package: &unit.name });
                                };
                                place
                            } else {
                                *early.get(&unit.package.0).ok_or(WorldError::SourceRecord { package: &unit.name })?
                            };
                            let it = match place {
                                Place::Checkout { dir } => (0, dir, SeenRoot::member(dir).map_err(|error| WorldError::MemberDir { package: &unit.name, error })?),
                                Place::Path { dir } => (0, dir, SeenRoot::Package),
                                Place::Pack { view, dir } => {
                                    let key = source_key(&mut fetch_plan, view, lock, unit.package, &unit.name, alloc)?;
                                    // Registry archives have one package at the root. A subdirectory
                                    // would select different files under the same crate key.
                                    if view.kind() == blaze_fetch::pack::Kind::Crate && !dir.is_empty() {
                                        return Err(WorldError::SourceRecord { package: &unit.name });
                                    }
                                    packs.push(view);
                                    origins.push(PackOrigin::Source { key });
                                    let tree = world_index(packs.len(), "source tree")?;
                                    if let Some(row) = corrections.find_text(&unit.name, &unit.version) {
                                        correct_pack(row, view, tree, dir, unit, corrected, &mut used, bump)?;
                                    }
                                    // A git dependency sees its repository, `/repo/<dir>`, as
                                    // its build script does (D230): the one rule, `fetched_seen`.
                                    let seen = blaze_scope::crate_env::fetched_seen(&package.source, dir)
                                        .map_err(|error| WorldError::RepoDir { package: &unit.name, error })?;
                                    (tree, dir, seen)
                                }
                            };
                            placed.insert(unit.package.0, it);
                            it
                        }
                    };
                    let mut base = GuardedString::with_capacity(12);
                    base.push_str("/");
                    push_u32(&mut base, tree);
                    base.push_str("/");
                    let shown = join(&base, dir);
                    let root: &'w str = bump.alloc_str(&join(&shown, &unit.root));
                    let mut shown_from = shown;
                    if !shown_from.ends_with('/') {
                        shown_from.push_str("/");
                    }
                    (root, bump.alloc_str(&shown_from), seen, matches!(seen, SeenRoot::Member { .. }))
                };
                let test_or_bench = matches!(unit.kind, UnitKind::IntegrationTest(_) | UnitKind::Bench(_));
                let bin_exes = pend.bin_exes;
                let facts = EnvFacts {
                    crate_name: &unit.crate_name,
                    package: Some((&unit.name, &unit.version)),
                    bin: match &unit.kind {
                        UnitKind::Bin(name) => Some(name.as_str()),
                        UnitKind::Lib | UnitKind::BuildScript | UnitKind::ProcMacro | UnitKind::Test { .. }
                        | UnitKind::IntegrationTest(_) | UnitKind::Example(_) | UnitKind::Bench(_) => None,
                    },
                    seen,
                    read_folder: shown_from,
                    build_script: unit.build_script.is_some(),
                    script: None,
                    test_or_bench,
                    bin_exes,
                    meta: graph.meta_of(unit.package).map(|meta| meta.vars()),
                };
                (root, shown_from, facts, Origin::Unit(id), unit.kind == UnitKind::ProcMacro, is_member, unit.name.as_str(), unit.version.as_str())
            }
            ListOrigin::Toolchain { unit, .. } => {
                let inner = c.root.as_str().strip_prefix(c.shown_from.as_str()).ok_or(WorldError::ToolchainRoot { krate: c.name, root: c.root.as_str() })?;
                let (root, shown_from, version): (&'w str, &'w str, &'w str) = if let Some(stored) = stored_list {
                    let missing = || WorldError::ToolchainCrateNotOpened { krate: c.name };
                    let pack = listed.side_manifest(pend.at).ok_or_else(missing)?;
                    let row = stored.find(pend.key).ok_or_else(missing)?;
                    let origin = PackOrigin::Shelf { digest: pack.digest };
                    stored_pack_dir(stored, row, origin, pack.kind, inner).ok_or_else(missing)?;
                    (stored.root(row), stored.shown_from(row), pack.version)
                } else {
                    // A macro-side toolchain crate: a tree of its own, its pack read by `open_list`.
                    let (bytes, version, digest) = listed.side_pack(pend.at).ok_or(WorldError::ToolchainCrateNotOpened { krate: c.name })?;
                    packs.push(shelf_pack(bytes, digest, c.name)?);
                    origins.push(PackOrigin::Shelf { digest });
                    let tree = world_index(packs.len(), "toolchain tree")?;
                    let mut base = GuardedString::with_capacity(12);
                    base.push_str("/");
                    push_u32(&mut base, tree);
                    base.push_str("/");
                    let root: &'w str = bump.alloc_str(&join(&base, inner));
                    let shown_from: &'w str = bump.alloc_str(&base);
                    (root, shown_from, version)
                };
                let facts = EnvFacts {
                    crate_name: c.name,
                    package: None,
                    bin: None,
                    seen: SeenRoot::Package,
                    read_folder: shown_from,
                    build_script: false,
                    script: None,
                    test_or_bench: false,
                    bin_exes: blaze_scope::crate_env::BinNames::NONE,
                    meta: None,
                };
                (root, shown_from, facts, Origin::Toolchain(unit), false, false, c.name, version)
            }
        };
        deps.clear();
        for &(name, d) in c.deps.iter() {
            deps.push((name, index(world_at(d).ok_or(WorldError::Cycle { krate: c.name })?)));
        }
        // A proc macro the list left without `proc_macro` (a dependency's, whose macros come
        // from the module store) names the target toolchain's, as it did. A member's proc macro
        // has the macro side's, or, refused for want of that side, none: another side's crates
        // are never taken in its place (rule 3).
        if proc_macro && !deps.iter().any(|(name, _)| *name == "proc_macro") && list.refused.binary_search_by_key(&pend.at, |r| r.krate).is_err() {
            let pm = sysroot.proc_macro.ok_or(WorldError::NoToolchainCrate { role: "proc_macro" })?;
            deps.push(("proc_macro", index(pm.0)));
        }
        deps.sort_unstable();
        deps.dedup();
        envs.push(CrateEnv::of(facts, alloc).map_err(WorldError::Env)?);
        crates.push(Crate {
            input: CrateInput {
                name: c.name,
                key: pend.key,
                edition: c.edition,
                implicit: c.implicit,
                root,
                shown_from,
                features: &c.features,
                deps: bump.alloc_slice_copy(deps),
                cfg: pend.cfg,
                script: None,
            },
            origin,
            units: pend.units,
            script: pend.script,
            proc_macro,
            member: is_member,
            package,
            version,
            side: pend.side,
        });
    }
    // Per unit of the graph, its target-side crate (a macro-side copy is not this map's).
    let mut crate_of_unit: GuardedVec<'w, Option<u32>> = GuardedVec::with_capacity(units.len());
    crate_of_unit.resize(units.len(), None);
    for (at, c) in list.crates.iter().enumerate().take(list.macro_from).skip(first) {
        if let ListOrigin::Unit(id) = c.origin {
            let slot = crate_of_unit.get_mut(id.index()).ok_or_else(|| missing_unit(c.name, "graph", false))?;
            *slot = Some(world_at(at).ok_or_else(|| missing_unit(c.name, "world crate", false))?);
        }
    }
    // Each crate the list refused, at its index in the world, with its typed refusal.
    let mut refused: GuardedVec<'w, RefusedCrate<'w>> = GuardedVec::with_capacity(list.refused.len());
    for r in list.refused.iter() {
        let c = list.crates.get(r.krate).ok_or_else(|| missing_unit("crate list", "refused crate", false))?;
        let krate = world_at(r.krate).ok_or(WorldError::Cycle { krate: c.name })?;
        refused.push(RefusedCrate { krate: index(krate), why: r.why.clone() });
    }
    refused.sort_unstable_by_key(|r| r.krate);
    let texts = Texts::freeze(checkout, packs, origins, corrected, envs, bump);
    Ok(World { crates, texts, sysroot, toolchain_crates: t, crate_of_unit, corrections: used, refused })
}

/// Lightweight world for build-script execution: holds only the toolchain crates (target and
/// macro sides, for `script_setting::ScriptSetup::open_recorded`) plus each script-reading
/// crate's `(script_subject, side, cfg)`, without opening or placing any fetched package.
pub struct ScriptWorld<'w> {
    pub world: World<'w>,
    pub script_cfgs: GuardedVec<'w, (ContentId, Side, &'w [(&'w str, Option<&'w str>)])>,
}

/// Builds a [`ScriptWorld`] from `listed` (already opened without touching any fetched package).
pub fn script_world<'w, B: AsRef<[u8]>>(
    graph: &'w UnitGraph<'w>,
    listed: &'w Listed<'w, B>,
    checkout: &'w dyn Tree,
    alloc: Bump<'w>,
) -> Result<ScriptWorld<'w>, WorldError<'w>> {
    let bump = alloc;
    with alloc = bump.alloc() { script_world_inner(graph, listed, checkout, bump) }
}

struct ScriptWork<'w> {
    alloc: Alloc<'w>,
    side_index: Vec<Option<usize>>,
    cfg_atoms: Vec<(&'w str, Option<&'w str>)>,
    candidates: Vec<(ContentId, Side, &'w [(&'w str, Option<&'w str>)], bool)>,
}

impl Drop for ScriptWork<'_> {
    fn drop(&mut self) {
        let alloc = self.alloc;
        let _candidates = crate::Scoped::take(&mut self.candidates, alloc);
        let _cfg_atoms = crate::Scoped::take(&mut self.cfg_atoms, alloc);
        let _side_index = crate::Scoped::take(&mut self.side_index, alloc);
    }
}

fn script_world_inner<'w, B: AsRef<[u8]>>(
    graph: &'w UnitGraph<'w>,
    listed: &'w Listed<'w, B>,
    checkout: &'w dyn Tree,
    bump: Bump<'w>,
) -> Result<ScriptWorld<'w>, WorldError<'w>> using alloc: Alloc<'w> {
    let list = &listed.list;
    let toolchain = &listed.toolchain;
    let units = &graph.units;
    let tc = toolchain.crates();
    let t = world_index(tc.len(), "toolchain")?;
    let count = tc.len().checked_add(listed.manifest.side_packs.len()).ok_or_else(|| missing_unit("script world", "crate count", false))?;
    world_index(count, "script world crate count")?;

    let mut work = WorldWork::new(alloc);
    let WorldWork { packs, origins, deps, envs, .. } = &mut work;
    packs.reserve_exact(count);
    origins.reserve_exact(count);
    for c in tc {
        let bytes = toolchain.opened_pack(c).ok_or(WorldError::ToolchainCrateNotOpened { krate: c.name })?;
        packs.push(shelf_pack(bytes, c.pack_digest, c.name)?);
        origins.push(PackOrigin::Shelf { digest: c.pack_digest });
    }

    let mut crates: GuardedVec<'w, Crate<'w>> = GuardedVec::with_capacity_in(count, alloc);
    envs.reserve_exact(count);
    for c in tc.iter() {
        let facts = EnvFacts {
            crate_name: c.name,
            package: None,
            bin: None,
            seen: SeenRoot::Package,
            read_folder: c.shown_from,
            build_script: false,
            script: None,
            test_or_bench: false,
            bin_exes: blaze_scope::crate_env::BinNames::NONE,
            meta: None,
        };
        envs.push(CrateEnv::of(facts, alloc).map_err(WorldError::Env)?);
        crates.push(Crate {
            input: CrateInput {
                name: c.name,
                key: c.key,
                edition: c.edition,
                implicit: c.implicit,
                root: c.root,
                shown_from: c.shown_from,
                features: c.features,
                deps: c.deps,
                cfg: c.cfg,
                script: None,
            },
            origin: Origin::Toolchain(c.unit),
            units: 0,
            script: Script::None,
            proc_macro: c.proc_macro,
            member: false,
            package: c.name,
            version: c.version,
            side: Side::Target,
        });
    }

    // Macro-side toolchain crates: assign their world indices first so deps remap cleanly.
    let mut script = ScriptWork { alloc, side_index: Vec::new(), cfg_atoms: Vec::new(), candidates: Vec::new() };
    let ScriptWork { side_index, cfg_atoms, candidates, .. } = &mut script;
    side_index.resize(list.crates.len(), None);
    let mut next_idx = tc.len();
    for (slot, c) in side_index.iter_mut().zip(list.crates.iter()).skip(list.macro_from) {
        if matches!(c.origin, ListOrigin::Toolchain { .. }) {
            *slot = Some(next_idx);
            next_idx = next_idx.checked_add(1).ok_or(WorldError::ToolchainCrateNotOpened { krate: c.name })?;
        }
    }
    for (at, c) in list.crates.iter().enumerate().skip(list.macro_from) {
        let ListOrigin::Toolchain { unit, .. } = c.origin else { continue };
        let (bytes, version, digest) = listed.side_pack(at).ok_or(WorldError::ToolchainCrateNotOpened { krate: c.name })?;
        packs.push(shelf_pack(bytes, digest, c.name)?);
        origins.push(PackOrigin::Shelf { digest });
        let tree = world_index(packs.len(), "toolchain tree")?;
        let inner = c.root.as_str().strip_prefix(c.shown_from.as_str()).ok_or(WorldError::ToolchainRoot { krate: c.name, root: c.root.as_str() })?;
        let mut base = GuardedString::with_capacity_in(12, alloc);
        base.push_str("/");
        push_u32(&mut base, tree);
        base.push_str("/");
        let root = bump.alloc_str(&join(&base, inner));
        let shown_from: &'w str = bump.alloc_str(&base);
        let facts = EnvFacts {
            crate_name: c.name,
            package: None,
            bin: None,
            seen: SeenRoot::Package,
            read_folder: shown_from,
            build_script: false,
            script: None,
            test_or_bench: false,
            bin_exes: blaze_scope::crate_env::BinNames::NONE,
            meta: None,
        };
        deps.clear();
        for &(name, d) in c.deps.iter() {
            let target_idx = side_index.get(d).copied().flatten()
                .ok_or(WorldError::ToolchainDependencyNotKept { krate: c.name, dep: name })?;
            deps.push((name, target_idx));
        }
        envs.push(CrateEnv::of(facts, alloc).map_err(WorldError::Env)?);
        crates.push(Crate {
            input: CrateInput {
                name: c.name,
                key: c.key,
                edition: c.edition,
                implicit: c.implicit,
                root,
                shown_from,
                features: &c.features,
                deps: bump.alloc_slice_copy(deps),
                cfg: &c.cfg,
                script: None,
            },
            origin: Origin::Toolchain(unit),
            units: 0,
            script: Script::None,
            proc_macro: false,
            member: false,
            package: c.name,
            version,
            side: Side::Macro,
        });
    }

    let served = served_units(graph, alloc);
    let mut subjects = BTreeMap::new_in(alloc);
    for (at, c) in list.crates.iter().enumerate().skip(list.toolchain) {
        let ListOrigin::Unit(id) = c.origin else { continue };
        let side = if list.macro_side(at) { Side::Macro } else { Side::Target };
        let unit = units.get(id.index()).ok_or_else(|| missing_unit(c.name, "graph", side == Side::Macro))?;
        let Some(script) = unit.build_script else { continue };
        let (subject, is_owner) = served_subject(graph, &served, script, unit, side, alloc)?;
        claim_script(&mut subjects, subject, unit.package, c.name)?;
        cfg_atoms.clear();
        cfg_atoms.extend_from_slice(&c.cfg);
        cfg_atoms.sort_unstable();
        cfg_atoms.dedup();
        let cfg: &'w [(&'w str, Option<&'w str>)] = bump.alloc_slice_copy(cfg_atoms);
        candidates.push((subject, side, cfg, is_owner));
    }

    // A harness can have fewer cfg atoms than the owner whose features define the run.
    candidates.sort_unstable_by_key(|row| (row.0.0, row.1 == Side::Macro, !row.3, row.2.len(), row.2));
    let mut script_cfgs = GuardedVec::with_capacity_in(candidates.len(), alloc);
    let mut previous = None;
    for &(subject, side, cfg, _) in candidates.iter() {
        if previous != Some((subject, side)) {
            script_cfgs.push((subject, side, cfg));
            previous = Some((subject, side));
        }
    }
    let sysroot = world_sysroot(toolchain)?;
    let world = World {
        crates,
        texts: Texts::freeze(checkout, packs, origins, &[], envs, bump),
        sysroot,
        toolchain_crates: t,
        crate_of_unit: GuardedVec::new_in(alloc),
        corrections: GuardedVec::new_in(alloc),
        refused: GuardedVec::new_in(alloc),
    };
    Ok(ScriptWorld { world, script_cfgs })
}

/// The exact prefix and suffix bind both paths to one tree, so parse its number once.
fn stored_pack_dir<'w>(
    stored: &crate::crate_list::CrateList<'w>,
    row: usize,
    origin: PackOrigin,
    kind: blaze_fetch::pack::Kind,
    relative_root: &str,
) -> Option<&'w str> {
    let shown = stored.shown_from(row);
    if stored.root(row).strip_prefix(shown)? != relative_root {
        return None;
    }
    let (number, folder) = shown.strip_prefix('/')?.split_once('/')?;
    if number.starts_with('0') || number.starts_with('+') {
        return None;
    }
    let Ok(index) = number.parse::<usize>() else { return None };
    let tree = stored.tree(index)?;
    if tree.origin != origin || tree.kind != kind {
        return None;
    }
    if folder.is_empty() {
        return Some("");
    }
    // Only git packs can contain a package below the tree root.
    let dir = folder.strip_suffix('/')?;
    (kind == blaze_fetch::pack::Kind::Git && !dir.is_empty()).then_some(dir)
}

/// Index only fetchable lock entries. Git keys are shared by commit, but a
/// package must name that exact commit in the lock and in its record.
struct SourceKeys<'w> {
    registry: BTreeMap<u32, (ContentId, [u8; 32]), Alloc<'w>>,
    git: BTreeMap<[u8; 20], ContentId, Alloc<'w>>,
}

fn source_key<'w>(
    fetch_plan: &mut Option<SourceKeys<'w>>,
    view: PackView<'w>,
    lock: &'w Lock<'w>,
    package: blaze_manifest::lock::LockId,
    name: &'w str,
    alloc: Alloc<'w>,
) -> Result<ContentId, WorldError<'w>> {
    let (key, kind, source) = planned_source(fetch_plan, lock, package, name, alloc)?;
    if view.kind() != kind || *view.source() != source {
        return Err(WorldError::SourceRecord { package: name });
    }
    Ok(key)
}

// GuardedString supplies fmt::Write and teardown for cap::String. SourceError
// owns its diagnostic as unit-graph Text beyond the scratch buffer's lifetime.
fn plan_error<'w>(alloc: Alloc<'w>, args: core::fmt::Arguments<'_>) -> WorldError<'w> {
    use core::fmt::Write;
    let mut message = GuardedString::new_in(alloc);
    if message.write_fmt(args).is_err() {
        message.push_str(" (source diagnostic formatting failed)");
    }
    WorldError::Source(SourceError::Plan { why: blaze_unit_graph::Text::from_str_in(message.as_str(), alloc) })
}

fn planned_source<'w>(
    fetch_plan: &mut Option<SourceKeys<'w>>,
    lock: &'w Lock<'w>,
    package: blaze_manifest::lock::LockId,
    name: &'w str,
    alloc: Alloc<'w>,
) -> Result<(ContentId, blaze_fetch::pack::Kind, [u8; 32]), WorldError<'w>> {
    let missing = || WorldError::SourceRecord { package: name };
    if fetch_plan.is_none() {
        let plan = blaze_fetch::plan::plan(lock, alloc).map_err(|cause| plan_error(alloc, format_args!("planning sources for {name}: {cause:?}")))?;
        let mut keys = SourceKeys { registry: BTreeMap::new_in(alloc), git: BTreeMap::new_in(alloc) };
        for unit in plan.units.iter() {
            match unit {
                blaze_fetch::Unit::Crate { package, sha256, .. } => {
                    keys.registry.insert(package.0, (unit.key(), *sha256));
                }
                blaze_fetch::Unit::Git { commit, .. } => {
                    keys.git.insert(commit.0, unit.key());
                }
            }
        }
        *fetch_plan = Some(keys);
    }
    let keys = fetch_plan.as_ref().ok_or_else(missing)?;
    match &lock.packages.get(package.index()).ok_or_else(missing)?.source {
        blaze_manifest::lock::LockSource::Registry { .. } => {
            let &(key, sha256) = keys.registry.get(&package.0).ok_or_else(missing)?;
            Ok((key, blaze_fetch::pack::Kind::Crate, sha256))
        }
        blaze_manifest::lock::LockSource::Path => Err(missing()),
        blaze_manifest::lock::LockSource::Git { url, commit, .. } => {
            let id = blaze_hex::decode_array::<20>(commit.as_bytes()).map_err(|cause| plan_error(alloc, format_args!("invalid Git commit for {name}: {cause}")))?;
            let mut source = [0u8; 32];
            source.get_mut(..id.len()).ok_or_else(missing)?.copy_from_slice(&id);
            if !url.as_str().starts_with("https://") {
                return Err(missing());
            }
            let key = keys.git.get(&id).copied().ok_or_else(missing)?;
            Ok((key, blaze_fetch::pack::Kind::Git, source))
        }
    }
}

/// The parts of a unit crate's key the world adds to the list's.
struct UnitKeyParts<'k, 'w> {
    /// Its cfg (the unit's; never a build script's atoms, D115 (B)), sorted and each once.
    cfg: &'k [(&'w str, Option<&'w str>)],
    /// Each dependency's extern name and key.
    deps: &'k [(&'w str, CrateItemKey)],
    /// [`implicit_key`] of its implicit externs.
    implicit_extern: CrateItemKey,
    /// A member's directory in the checkout (the root it sees, D96).
    member: Option<(bool, &'w str)>,
}

/// Length-prefixed bytes, so no two inputs write the same stream.
fn put(bytes: &mut Vec<u8>, s: &[u8]) using alloc: Alloc<'_> {
    bytes.extend_from_slice(&crate::len_bytes(s.len()));
    bytes.extend_from_slice(s);
}

fn put_cfg(bytes: &mut Vec<u8>, cfg: &[(&str, Option<&str>)]) using alloc: Alloc<'_> {
    put(bytes, &crate::len_bytes(cfg.len()));
    for &(name, value) in cfg {
        put(bytes, name.as_bytes());
        put(bytes, &[u8::from(value.is_some())]);
        if let Some(value) = value {
            put(bytes, value.as_bytes());
        }
    }
}

/// A unit crate's key: its IDENTITY, never its text (its item ids are made from it, so a body
/// or `pub fn` edit leaves it equal). The list's key (package as the lock writes it, kind,
/// binary, side, features), then what the world adds.
fn unit_crate_key<'w>(
    c: &UnitCrate<'w>,
    unit: &Unit<'w>,
    package: &blaze_manifest::lock::LockPackage<'w>,
    parts: &UnitKeyParts<'_, 'w>,
    corrections: &blaze_fetch::correct::Table<Alloc<'w>>,
    bytes: &mut Vec<u8>,
) -> CrateItemKey using alloc: Alloc<'_> {
    put(bytes, &c.key.0.0);
    put(bytes, unit.crate_name.as_bytes());
    put(bytes, unit.root.as_bytes());
    put(bytes, &implicit_bytes(&c.implicit));
    put(bytes, &[c.edition.byte()]);
    put_cfg(bytes, parts.cfg);
    put(bytes, &crate::len_bytes(parts.deps.len()));
    for (name, key) in parts.deps.iter() {
        put(bytes, name.as_bytes());
        put(bytes, &key.0.0);
    }
    put(bytes, b"\0implicit");
    put(bytes, &parts.implicit_extern.0.0);
    // A member's directory: the root it sees is `/workspace/<dir>` (D96 (3), rule 21).
    if let Some((checkout, dir)) = parts.member {
        put(bytes, &[u8::from(checkout)]);
        put(bytes, dir.as_bytes());
    }
    // A package read corrected (D58) is keyed by the row too.
    if let Some(row) = corrections.find_text(&package.name, &unit.version) {
        put(bytes, b"\0corrected");
        put(bytes, &row.digest());
    }
    // A registry crate's archive checksum, as the lock writes it (rule 21: a key covers every
    // input): name, version and registry do not say WHICH bytes; an archive replaced under one
    // version must not find the old names record (lane BD4, found by its archive control).
    if let (blaze_manifest::lock::LockSource::Registry { .. }, blaze_manifest::lock::Checksum::Sha256(sum)) = (&package.source, &package.checksum) {
        put(bytes, b"\0registry archive sha256");
        put(bytes, sum.as_bytes());
    }
    CrateItemKey(ContentId::of("blaze world crate 4", bytes))
}

/// A macro-side toolchain crate's key: the list's (its pack and features under the side's
/// domain), its name, cfg (the side's target atoms) and its dependencies' keys.
fn side_toolchain_key<'w>(c: &'w UnitCrate<'w>, cfg: &[(&str, Option<&str>)], deps: &[(&'w str, CrateItemKey)], bytes: &mut Vec<u8>) -> Result<CrateItemKey, WorldError<'w>> using alloc: Alloc<'_> {
    put(bytes, &c.key.0.0);
    put(bytes, c.name.as_bytes());
    let root = c.root.as_str().strip_prefix(c.shown_from.as_str()).ok_or(WorldError::ToolchainRoot { krate: c.name, root: c.root.as_str() })?;
    put(bytes, root.as_bytes());
    put(bytes, &implicit_bytes(&c.implicit));
    put_cfg(bytes, cfg);
    put(bytes, &crate::len_bytes(deps.len()));
    for (name, key) in deps.iter() {
        put(bytes, name.as_bytes());
        put(bytes, &key.0.0);
    }
    Ok(CrateItemKey(ContentId::of("blaze world macro-side toolchain crate 2", bytes)))
}
