//! A cargo workspace's crates for [`resolve_crates`](crate::resolve::resolve_crates)
//! (docs/plan/design/bottom.md, section 6): the units blaze-unit-graph found, and the
//! toolchain's library units their `std`, `core` and `alloc` are, turned into one crate list.
//! Sans-IO: the caller reads the graph, the lock and the toolchain manifest, and serves the
//! texts at the paths given here.
//!
//! Which units: the target-side `Lib` and `Bin` units the workspace members reach, and the
//! `ProcMacro` units among them (a proc macro is a crate of the graph, since its macros are
//! what its dependents' paths name). A dependency's proc macro is kept without its
//! dependencies (its records come from the module store); a MEMBER's proc macro has its
//! dependency closure again as crates of the macro side, `wasm32-wasip1`'s (D89 (a), rule 10:
//! the `macro_side` module), or, with no such toolchain cut, is refused as its own crate
//! ([`UnitCrates::refused`]). Never a `Test` or a `BuildScript` unit. A kept unit depending on
//! a unit not kept is [`UnitsError::DependencyNotKept`], naming both.
//!
//! The toolchain's units are the closure of `std`, `core` and `alloc` (and bstd, when a kept
//! unit is of a blaze edition) over the target side's dependencies, as blaze-ladder's
//! crates.rs takes them.
//!
//! Paths. Each crate's files are under a path of its own, never the disk's: a workspace unit's
//! under `/package/<lock index>/` followed by the file's path in its package (every unit of a
//! package shares it), a toolchain unit's under `/toolchain/<unit>/` followed by its path in
//! its crate's pack. [`Origin`] says which, for the caller's `SourceTexts`.
//!
//! Keys. A crate's [`CrateItemKey`] is independent of the checkout location (rules 21 and 25). A
//! workspace unit's key covers the locked package name, version and source, target kind and
//! name, package-relative root, edition, side and features. A toolchain unit's key covers its
//! pack digest, unit kind, full manifest edition and features. Macro-side keys use a separate domain.
//!
//! cfg. A workspace unit's cfg is [`Unit::cfg`] (the target's atoms, the profile's and the
//! unit's features) and, for a unit with a build script, its script's `rustc-cfg` atoms once
//! [`UnitCrates::join_scripts`] is given the script's outputs record; a unit with a build
//! script and no record joined is counted apart ([`UnitCrates::build_scripts`]).

#![blaze::sans_io]

use core::fmt;
use core::fmt::Write as _;

#[cfg(feature = "build-script")]
use blaze_build_script::OutputsRef;
use blaze_expand::seen::{MemberDirError, SeenRoot};
use blaze_hash::cap::Map;
use blaze_id::{ContentId, CrateItemKey};
use blaze_manifest::lock::{Lock, LockId};
use blaze_own::blaze_int::idx;
use blaze_own::cap::Vec;
use blaze_own::Alloc;
use blaze_surface::Edition;
use blaze_toolchain::{Role, ToolchainView, UnitKind as ToolchainKind};
use blaze_unit_graph::{Implicit, StdIs, Unit, UnitGraph, UnitId, UnitKind, implicit};
use edition::PackageEdition;

use crate::graph::{CrateId, Sysroot};
use crate::guarded::{GuardedString, GuardedVec, guard};
use crate::resolve::CrateInput;

mod macro_crate;
mod macro_side;
mod names_refusal;

pub use macro_side::{MACRO_TARGET, RefusedCrate};

#[cfg(test)]
#[path = "tests/units.rs"]
mod tests;

#[cfg(all(test, feature = "build-script"))]
#[path = "tests/units_script.rs"]
mod script_tests;

#[cfg(test)]
#[path = "tests/macro_side_names.rs"]
mod macro_side_names;

#[cfg(test)]
#[path = "tests/no_macro_toolchain_named.rs"]
mod no_macro_toolchain_named;

#[cfg(test)]
#[path = "tests/macro_crate_prelude.rs"]
mod macro_crate_prelude;

#[cfg(test)]
#[path = "tests/macro_side_prelude.rs"]
mod macro_side_prelude;

/// The profile's atoms a toolchain unit is lowered under, beside its target's: `dev`, as the
/// unit graph gives a workspace unit.
const PROFILE: &[(&str, Option<&str>)] = &[("debug_assertions", None)];

/// Where a crate's files are.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Origin {
    /// A unit of the workspace's graph: its files are its package's, under
    /// `/package/<lock index>/`.
    Unit(UnitId),
    /// A toolchain unit (its index among the target's units): its files are its crate's pack,
    /// under `/toolchain/<unit>/`.
    Toolchain { unit: u32, krate: u32 },
}

/// A workspace member: its package in the lock and its directory under the workspace, the
/// one it sees itself at (`/workspace/<dir>`, D96 (3)).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Member<'m> {
    id: LockId,
    seen: SeenRoot<'m>,
}

impl<'m> Member<'m> {
    /// The member `id` at `dir` under the workspace (`""` for the root package); a `dir` that
    /// is not a plain path under it is refused by name.
    pub fn new(id: LockId, dir: &'m str) -> Result<Member<'m>, MemberDirError<'m>> {
        Ok(Member { id, seen: SeenRoot::member(dir)? })
    }

    /// Its package in the lock.
    pub fn id(&self) -> LockId {
        self.id
    }
}

/// One crate of the list.
pub struct UnitCrate<'a> {
    pub name: &'a str,
    pub origin: Origin,
    pub key: CrateItemKey,
    pub edition: Edition,
    pub implicit: Implicit,
    pub root: GuardedString<'a>,
    /// The folder its files are read under (`/package/<lock index>/`): the reader's path space.
    pub shown_from: GuardedString<'a>,
    /// The root the crate sees (D96): `/package` for a dependency or a toolchain crate,
    /// `/workspace/<dir>` for a member ([`Member`]).
    pub seen: SeenRoot<'a>,
    pub features: GuardedVec<'a, &'a str>,
    /// The name it calls each dependency, and that crate's index in [`UnitCrates::crates`].
    pub deps: GuardedVec<'a, (&'a str, usize)>,
    pub cfg: GuardedVec<'a, (&'a str, Option<&'a str>)>,
    /// A workspace unit with a build script. Its script's `rustc-cfg` atoms are in
    /// [`Self::cfg`] exactly when [`Self::script`] is `Some` ([`UnitCrates::join_scripts`]).
    pub build_script: bool,
    /// Its build script's outputs record, once joined: its cfg atoms are in [`Self::cfg`] and
    /// its crate digest in [`Self::key`].
    #[cfg(feature = "build-script")]
    pub script: Option<OutputsRef<'a>>,
}

/// The crates of a workspace and its toolchain, by index (a [`CrateId`]).
pub struct UnitCrates<'a> {
    pub crates: GuardedVec<'a, UnitCrate<'a>>,
    pub(crate) bins: crate::crate_env::PackageBins<'a>,
    pub sysroot: Sysroot,
    /// How many toolchain crates lead [`Self::crates`]; the workspace's follow.
    pub toolchain: usize,
    /// Of the workspace's crates, those with a build script whose record is not joined.
    pub build_scripts: usize,
    /// The crates of [`Self::crates`] that cannot be made, each with why (rule 20: the list
    /// is still made; whoever asks for one of these crates' names is given its refusal, by
    /// [`Self::refusal`]). Sorted by index, each once.
    pub refused: GuardedVec<'a, RefusedCrate<'a>>,
    /// The crates at this index and past it are the macro side's (`macro_side`: a member proc
    /// macro's dependency closure under `wasm32-wasip1`'s cfg, and that target's toolchain
    /// crates); [`Self::crates`]'s length when there are none. A loader gives such a crate
    /// only facts of that side (never the host's build-script record).
    pub macro_from: usize,
    /// The crates before [`Self::macro_from`] built for the macro side all the same: each member
    /// proc macro and its library test harness (`macro_side`), whose dependencies are that
    /// side's copies and whose cfg is that side's. Sorted, each once.
    pub built_for_macro: GuardedVec<'a, usize>,
    alloc: Alloc<'a>,
}

impl<'a> UnitCrates<'a> {
    /// Whether the crate at `krate` is built for the macro side: one past
    /// [`Self::macro_from`], or a member's proc macro or its harness
    /// ([`Self::built_for_macro`]). The one answer of a crate's side (rule 30).
    pub fn macro_side(&self, krate: usize) -> bool {
        krate >= self.macro_from || self.built_for_macro.binary_search(&krate).is_ok()
    }

    /// Why the crate at `krate` cannot be made, when it cannot: its names are refused with
    /// this error, naming it, instead of resolved.
    pub fn refusal(&self, krate: usize) -> Option<&UnitsError<'a>> {
        self.refused.iter().find(|r| r.krate == krate).map(|r| &r.why)
    }
    /// The inputs of one `resolve_crates` call, by the same index.
    pub fn inputs(&self) -> GuardedVec<'a, CrateInput<'_>> {
        let mut out = GuardedVec::with_capacity_in(self.crates.len(), self.alloc);
        for c in self.crates.iter() {
            out.push(CrateInput {
                name: c.name,
                key: c.key,
                edition: c.edition,
                implicit: c.implicit,
                root: c.root.as_str(),
                shown_from: c.shown_from.as_str(),
                features: &c.features,
                deps: &c.deps,
                cfg: &c.cfg,
                #[cfg(feature = "build-script")]
                script: c.script,
            });
        }
        out
    }

    /// Joins each crate's build-script outputs record, by the same index (`None`: no record
    /// for that crate): the record's `cargo::rustc-cfg` atoms go into the crate's cfg (bare
    /// names and `key="value"` pairs alike), its crate digest into the crate's key (rule 21:
    /// the cfg is an input of the names), and the record itself into [`UnitCrate::script`],
    /// which [`Self::inputs`] hands on. This is the one place a script's cfg reaches a
    /// crate of this list; a crate is matched by its index, so two versions of one package
    /// take each its own record.
    ///
    /// Refused: a list of another length, a record for a crate with no build script, and a
    /// crate joined twice.
    #[cfg(feature = "build-script")]
    pub fn join_scripts(&mut self, scripts: &[Option<OutputsRef<'a>>]) -> Result<(), UnitsError<'a>> {
        if scripts.len() != self.crates.len() {
            return Err(UnitsError::ScriptsCount { crates: self.crates.len(), given: scripts.len() });
        }
        // Refuse the whole batch before changing keys, cfgs or the remaining count.
        let mut remaining = self.build_scripts;
        for (c, record) in self.crates.iter().zip(scripts) {
            if record.is_none() {
                continue;
            }
            if !c.build_script {
                return Err(UnitsError::RecordWithoutScript { krate: c.name });
            }
            if c.script.is_some() {
                return Err(UnitsError::ScriptJoinedTwice { krate: c.name });
            }
            remaining = remaining.checked_sub(1).ok_or(UnitsError::RecordWithoutScript { krate: c.name })?;
        }
        let alloc = self.alloc;
        for (c, record) in self.crates.iter_mut().zip(scripts) {
            let Some(record) = *record else { continue };
            let (cfg, key) = script_joined(&c.cfg, c.key, record, alloc);
            c.cfg = cfg;
            c.key = key;
            c.script = Some(record);
        }
        self.build_scripts = remaining;
        Ok(())
    }
}

/// A crate's cfg and key with its build script's outputs `record` joined: the cfg is the
/// unit's atoms and the record's `cargo::rustc-cfg` atoms (a bare name, or a name with its
/// value: `curve25519_dalek_bits="64"`), sorted and each once; the key is the unit's key and
/// the record's crate digest ([`OutputsRef::crate_digest`]: what of the record the crate's
/// text can read, its cfgs among it).
#[cfg(feature = "build-script")]
pub fn script_joined<'a>(
    cfg: &[(&'a str, Option<&'a str>)],
    key: CrateItemKey,
    record: OutputsRef<'a>,
    alloc: Alloc<'a>,
) -> (GuardedVec<'a, (&'a str, Option<&'a str>)>, CrateItemKey) {
    let mut joined = GuardedVec::with_capacity_in(cfg.len(), alloc);
    joined.extend(cfg.iter().copied());
    joined.extend(record.cfgs());
    joined.sort_unstable();
    joined.dedup();
    let mut bytes = [0u8; 64];
    bytes[..32].copy_from_slice(&key.0.0);
    bytes[32..].copy_from_slice(&record.crate_digest().0);
    (joined, CrateItemKey(ContentId::of("blaze workspace unit with script 1", &bytes)))
}

/// Why no crate list: each names the crates and what of them.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum UnitsError<'a> {
    /// The toolchain manifest holds no sysroot for the triple.
    NoTarget { triple: &'a str },
    /// A workspace unit index is outside the graph or its parallel tables.
    MissingUnitRow { index: usize, rows: usize },
    /// A target dependency names a row outside its unit table.
    MissingToolchainRow { index: usize, rows: usize },
    /// Distinct target libraries in bstd's dependency closure provide the same lang items.
    AmbiguousProvider { package: &'a str, first: usize, second: usize },
    /// A dependency on a lang provider must use the target's pinned version.
    ProviderVersion { package: &'a str, requested: &'a str, pinned: &'a str },
    /// The pinned provider would remove a feature requested by the graph.
    ProviderFeature { package: &'a str, feature: &'a str },
    /// A kept crate depends on a unit this list does not keep.
    DependencyNotKept { krate: &'a str, kind: &'static str, dep: &'a str, dep_kind: &'static str, dep_for_host: bool },
    /// A toolchain crate has an unknown package edition.
    ToolchainEdition { krate: &'a str, written: &'a str, error: edition::NoEdition },
    /// A toolchain unit or its crate index cannot be encoded.
    IndexOverflow { krate: &'a str, index: usize },
    /// A unit's root file leaves its package's folder (`..` past it).
    RootLeavesPackage { krate: &'a str, root: &'a str },
    /// [`UnitCrates::join_scripts`] was given a list not as long as the crate list.
    #[cfg(feature = "build-script")]
    ScriptsCount { crates: usize, given: usize },
    /// A build-script outputs record was given for a crate with no build script.
    #[cfg(feature = "build-script")]
    RecordWithoutScript { krate: &'a str },
    /// A crate was given a build-script outputs record after one was joined.
    #[cfg(feature = "build-script")]
    ScriptJoinedTwice { krate: &'a str },
    /// A member's proc macro `krate` needs the macro side's toolchain crates (`core`, `alloc`,
    /// `std`, `proc_macro` for `target`, rule 10) and the toolchain was not cut with them.
    /// A refusal of that one crate ([`UnitCrates::refused`]), never of the list.
    NoMacroToolchain { krate: &'a str, target: &'static str },
}

impl fmt::Display for UnitsError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            UnitsError::NoTarget { triple } => write!(f, "the toolchain holds no sysroot for `{triple}`"),
            UnitsError::MissingUnitRow { index, rows } => write!(f, "workspace unit index {index} outside {rows} rows"),
            UnitsError::MissingToolchainRow { index, rows } => write!(f, "toolchain dependency index {index} outside {rows} target rows"),
            UnitsError::AmbiguousProvider { package, first, second } => {
                write!(f, "bstd depends on two providers of `{package}` at toolchain rows {first} and {second}")
            }
            UnitsError::ProviderVersion { package, requested, pinned } => {
                write!(f, "dependency `{package}` requires version {requested}, but the sysroot pins {pinned}")
            }
            UnitsError::ProviderFeature { package, feature } => {
                write!(f, "the pinned sysroot provider `{package}` lacks requested feature `{feature}`")
            }
            UnitsError::DependencyNotKept { krate, kind, dep, dep_kind, dep_for_host } => write!(
                f,
                "crate `{krate}` ({kind}) depends on `{dep}`, a {dep_kind} unit (for host: {dep_for_host}) the workspace's crates do not keep"
            ),
            UnitsError::IndexOverflow { krate, index } => write!(f, "toolchain crate `{krate}` index {index} exceeds u32"),
            UnitsError::ToolchainEdition { krate, written, error } => {
                write!(f, "the toolchain crate `{krate}` has the edition `{written}`: {error}")
            }
            UnitsError::RootLeavesPackage { krate, root } => write!(f, "crate `{krate}`: its root `{root}` leaves its package's folder"),
            #[cfg(feature = "build-script")]
            UnitsError::ScriptsCount { crates, given } => {
                write!(f, "build-script records were given for {given} crates; the crate list holds {crates} (one entry per crate, by index)")
            }
            #[cfg(feature = "build-script")]
            UnitsError::RecordWithoutScript { krate } => {
                write!(f, "crate `{krate}` was given a build-script outputs record and has no build script")
            }
            #[cfg(feature = "build-script")]
            UnitsError::ScriptJoinedTwice { krate } => {
                write!(f, "crate `{krate}` was given a build-script outputs record twice (rule 21: one record per crate)")
            }
            UnitsError::NoMacroToolchain { krate, target } => write!(
                f,
                "the proc macro `{krate}` is built for `{target}` (rule 10) and the toolchain shelf has no {target} side (its `core`, `alloc`, `std` and `proc_macro`): its names are not resolved without them, and the host's crates are not taken instead; cut the shelf with its macro side (scripts/src/bin/toolchain_cut.rs with `\"macro_side\": true`, D89 (a))"
            ),
        }
    }
}

/// The workspace's crates and the toolchain's they need. `members` are the workspace's
/// packages (their target-side `Lib` and `Bin` units are the roots); `toolchain` the installed
/// toolchain's manifest, read for `triple`.
pub fn unit_crates<'a>(
    graph: &'a UnitGraph<'_>,
    lock: &'a Lock<'_>,
    members: &[Member<'a>],
    toolchain: ToolchainView<'a>,
    triple: &'a str,
    alloc: Alloc<'a>,
) -> Result<UnitCrates<'a>, UnitsError<'a>> {
    with alloc = alloc { collect_units(graph, lock, members, Some((toolchain, triple))) }
}

/// Assemble workspace units for a freestanding build. The caller must check
/// the resolved root attributes of every crate for `#![no_core]`.
pub fn freestanding_units<'a>(
    graph: &'a UnitGraph<'_>,
    lock: &'a Lock<'_>,
    members: &[Member<'a>],
    alloc: Alloc<'a>,
) -> Result<UnitCrates<'a>, UnitsError<'a>> {
    with alloc = alloc { collect_units(graph, lock, members, None) }
}

fn collect_units<'a>(
    graph: &'a UnitGraph<'_>,
    lock: &'a Lock<'_>,
    members: &[Member<'a>],
    installed: Option<(ToolchainView<'a>, &'a str)>,
) -> Result<UnitCrates<'a>, UnitsError<'a>> using alloc: Alloc<'a> {
    let units = graph.units.as_slice();
    // Both sides of the graph share the first directory declared for each package.
    let mut member_roots = guard(Map::new(), alloc);
    for member in members {
        member_roots.0.entry(member.id).or_insert(member.seen);
    }
    let members = &member_roots.0;
    // The workspace's units, by a work list from the members' target-side libraries and binaries.
    let mut reached = guard(Vec::from_elem(false, units.len()), alloc);
    let mut todo = guard(Vec::new(), alloc);
    // A proc macro's code (the proc macro and its library test harness, both built for the
    // host by the unit graph: units/macro_crate.rs) is a crate of this list whose dependencies
    // are not: a member's are the macro side's (`macro_side`), a dependency's come from the
    // module store.
    let macro_crates = macro_crate::MacroCrates::new(units, alloc);
    let target_kind = |u: &Unit<'_>| matches!(u.kind, UnitKind::Lib | UnitKind::Bin(_) | UnitKind::Test { .. } | UnitKind::IntegrationTest(_) | UnitKind::Example(_) | UnitKind::Bench(_));
    for (at, u) in units.iter().enumerate() {
        // UnitGraph and Lock are separate public inputs. Validate the dense
        // indices once, before either side walks edges or reads package keys.
        let invalid = |dep, dep_kind| UnitsError::DependencyNotKept {
            krate: u.crate_name.as_str(), kind: kind_name(&u.kind), dep, dep_kind, dep_for_host: u.for_host,
        };
        if u32::try_from(at).is_err() {
            return Err(invalid(u.name.as_str(), "unit outside the u32 index space"));
        }
        if u.package.index() >= lock.packages.len() {
            return Err(invalid(u.name.as_str(), "package missing from the lock"));
        }
        if let Some(dep) = u.deps.iter().find(|d| d.unit.index() >= units.len()) {
            return Err(invalid(dep.name.as_str(), "missing dependency"));
        }
        // A member's test unit is a root too (the graph makes one only when tests are asked:
        // `Ask::tests`): left out, `--tests` solved no unit with `test` in its cfg. A member
        // proc macro's harness is one though it is a host unit.
        if members.contains_key(&u.package) && ((!u.for_host && target_kind(u)) || (u.kind != UnitKind::ProcMacro && macro_crates.is_macro_crate(u))) {
            todo.0.push(at);
        }
    }
    // Match blaze-cli's lang providers by package and library, never by edge alias.
    // Only bstd's own dependencies establish pins. A substituted edge itself
    // roots its pinned row even when no surviving workspace unit needs bstd.
    let mut providers = [
        ("blaze-own", "blaze_own", Role::Blaze, None),
        ("blaze-machine", "blaze_machine", Role::Blaze, None),
        ("blaze-std", "bstd", Role::Bstd, None),
    ];
    let pinned = if let Some((toolchain, triple)) = installed {
        let rows = toolchain.units(triple).ok_or(UnitsError::NoTarget { triple })?;
        let all = GuardedVec::from_iter_in(rows, alloc);
        let sys = blaze_toolchain::sysroot(&toolchain, triple, false).ok_or(UnitsError::NoTarget { triple })?;
        let closure = toolchain_closure(&all, GuardedVec::from_iter_in([idx(sys.bstd.0)], alloc))?;
        for (index, (row, &reachable)) in all.iter().zip(closure.iter()).enumerate() {
            if reachable && row.kind == ToolchainKind::Lib && !row.for_host {
                let krate = toolchain.krate(row.krate);
                for (package, lib, role, pinned) in &mut providers {
                    if krate.name == *package && krate.lib == *lib && krate.role == *role {
                        if let Some((first, _, _)) = pinned.replace((index, krate.version, *row)) {
                            return Err(UnitsError::AmbiguousProvider { package: *package, first, second: index });
                        }
                    }
                }
            }
        }
        Some((toolchain, triple, sys, all))
    } else {
        None
    };
    let mut at_of = guard(Vec::from_elem(usize::MAX, units.len()), alloc);
    while let Some(at) = todo.0.pop() {
        let (Some(seen), Some(slot), Some(u)) = (reached.0.get_mut(at), at_of.0.get_mut(at), units.get(at)) else {
            return Err(UnitsError::MissingUnitRow { index: at, rows: units.len() });
        };
        if *seen || *slot != usize::MAX {
            continue;
        }
        if u.kind == UnitKind::Lib && !u.for_host && !members.contains_key(&u.package) {
            let package = u.name.as_str();
            let provider = providers.iter().find_map(|&(name, lib, _, provider)| {
                let pinned = provider?;
                (package == name && u.crate_name.as_str() == lib && lock.package(u.package).name.as_str() == name).then_some(pinned)
            });
            if let Some((index, pinned, row)) = provider {
                let requested = u.version.as_str();
                if requested != pinned {
                    return Err(UnitsError::ProviderVersion { package, requested, pinned });
                }
                for feature in u.features.iter().map(|f| f.as_str()) {
                    if !row.features().any(|enabled| enabled == feature) {
                        return Err(UnitsError::ProviderFeature { package, feature });
                    }
                }
                *slot = index;
                continue;
            }
        }
        *seen = true;
        if !macro_crates.is_macro_crate(u) {
            todo.0.extend_from_iter(u.deps.iter().map(|d| d.unit.index()));
        }
    }
    let reached = reached.0.as_slice();
    let kept = |at: usize| {
        let u = &units[at];
        macro_crates.is_macro_crate(u) || (!u.for_host && target_kind(u))
    };
    let blaze = units.iter().enumerate().any(|(at, u)| reached[at] && kept(at) && matches!(macro_crates.unit_implicit(u).std, StdIs::Bstd(_)));
    // The program's own need of Rust's std is its own edge; a toolchain crate's is its row's
    // (blaze_toolchain::implied): std is listed iff a crate of the closure names it.
    let rust_std = units
        .iter()
        .enumerate()
        .any(|(at, u)| reached[at] && kept(at) && matches!(macro_crates.unit_implicit(u).std, StdIs::Rust));
    let rust_test = units.iter().enumerate().any(|(at, u)| {
        reached[at]
            && kept(at)
            && !macro_crates.is_macro_crate(u)
            && matches!(macro_crates.unit_implicit(u).std, StdIs::Rust)
            && matches!(u.kind, UnitKind::Bench(_) | UnitKind::Test { .. } | UnitKind::IntegrationTest(_))
    });

    let mut crates: GuardedVec<'a, UnitCrate<'a>> = GuardedVec::new_in(alloc);
    let (sysroot, test_crate) = match pinned {
        Some((toolchain, triple, sys, all)) => toolchain_crates(
            toolchain, triple, sys, &all, at_of.0.as_mut_slice(), rust_std, blaze, rust_test, &mut crates,
        )?,
        None => (Sysroot::default(), None),
    };
    let first = crates.len();

    let mut next = first;
    for (at, slot) in at_of.0.as_mut_slice().iter_mut().enumerate() {
        if reached[at] && kept(at) {
            *slot = next;
            next += 1;
        }
    }
    let at_of = at_of.0.as_slice();
    let mut build_scripts = 0;
    for (at, u) in units.iter().enumerate() {
        let &slot = at_of.get(at).ok_or(UnitsError::MissingUnitRow { index: at, rows: at_of.len() })?;
        if slot == usize::MAX || slot < first {
            continue;
        }
        let name = u.crate_name.as_str();
        if installed.is_none() && macro_crates.is_macro_crate(u) {
            return Err(UnitsError::NoMacroToolchain { krate: name, target: blaze_toolchain::MACRO_TRIPLE });
        }
        let base = numbered("/package/", u.package.0, alloc);
        let root = joined_root(&base, u.root.as_str()).ok_or(UnitsError::RootLeavesPackage { krate: name, root: u.root.as_str() })?;
        let mut deps = GuardedVec::new_in(alloc);
        // A proc macro's code's dependencies are the host's, not in this list (a member's are
        // pointed at the macro side's copies by `macro_side`).
        if !macro_crates.is_macro_crate(u) {
            for d in u.deps.iter() {
                let to = at_of[d.unit.index()];
                if to == usize::MAX {
                    let dep = &units[d.unit.index()];
                    return Err(UnitsError::DependencyNotKept {
                        krate: name,
                        kind: kind_name(&u.kind),
                        dep: d.name.as_str(),
                        dep_kind: kind_name(&dep.kind),
                        dep_for_host: dep.for_host,
                    });
                }
                deps.push((d.name.as_str(), to));
            }
            if let Some(tc_test) = test_crate {
                if matches!(macro_crates.unit_implicit(u).std, StdIs::Rust)
                    && matches!(u.kind, UnitKind::Bench(_) | UnitKind::Test { .. } | UnitKind::IntegrationTest(_))
                    && !deps.iter().any(|(n, _)| *n == "test")
                {
                    deps.push(("test", tc_test));
                }
            }
        }
        let mut features = GuardedVec::with_capacity_in(u.features.len(), alloc);
        features.extend(u.features.iter().map(|f| f.as_str()));
        let mut cfg = GuardedVec::with_capacity_in(u.cfg.len(), alloc);
        cfg.extend(u.cfg.iter().map(|a| (a.name.as_str(), a.value.as_ref().map(|v| v.as_str()))));
        build_scripts += usize::from(u.build_script.is_some());
        crates.push(UnitCrate {
            name,
            origin: Origin::Unit(UnitId(u32::try_from(at).map_err(|_| UnitsError::DependencyNotKept {
                krate: name, kind: kind_name(&u.kind), dep: u.name.as_str(), dep_kind: "unit outside the u32 index space", dep_for_host: u.for_host,
            })?)),
            key: unit_key(u, lock.package(u.package).source_text.as_str()),
            edition: edition_of(u.edition.syntax),
            // A proc macro's library test harness is given what the proc macro is (`proc_macro`
            // in its extern prelude): units/macro_crate.rs, the one rule.
            implicit: macro_crates.unit_implicit(u),
            root,
            shown_from: base,
            seen: members.get(&u.package).copied().unwrap_or(SeenRoot::Package),
            features,
            deps,
            cfg,
            build_script: u.build_script.is_some(),
            #[cfg(feature = "build-script")]
            script: None,
        });
    }
    // A member's proc macro is built from the macro side's crates (D89 (a)), or refused alone.
    let mut refused = GuardedVec::new_in(alloc);
    let macro_from = crates.len();
    let mut built_for_macro = GuardedVec::new_in(alloc);
    if let Some((toolchain, _)) = installed {
        macro_side::add_macro_side(graph, &macro_crates, lock, members, toolchain, at_of, &mut crates, &mut build_scripts, &mut refused, &mut built_for_macro)?;
    }
    built_for_macro.sort_unstable();
    built_for_macro.dedup();
    let bins = crate::crate_env::PackageBins::of(graph, alloc);
    Ok(UnitCrates { crates, bins, sysroot, toolchain: first, build_scripts, refused, macro_from, built_for_macro, alloc })
}

/// Follow target dependencies once per row. Proc macros' dependencies live on the host.
fn toolchain_closure<'a>(
    all: &[blaze_toolchain::UnitRow<'a>],
    mut todo: GuardedVec<'a, usize>,
) -> Result<GuardedVec<'a, bool>, UnitsError<'a>> {
    let mut keep = GuardedVec::with_capacity_in(all.len(), todo.allocator());
    keep.resize(all.len(), false);
    while let Some(u) = todo.pop() {
        let Some((seen, row)) = keep.get_mut(u).zip(all.get(u)) else {
            return Err(UnitsError::MissingToolchainRow { index: u, rows: all.len() });
        };
        if !*seen {
            *seen = true;
            if row.kind != ToolchainKind::ProcMacro {
                todo.extend(row.deps().map(|(_, d)| idx(d)));
            }
        }
    }
    Ok(keep)
}

/// The toolchain units reachable from core and alloc (and Rust's std when `rust_std`, bstd
/// when `blaze`) for `triple`'s target side, by the rows' edges (a crate's implied sysroot
/// edges among them, so std comes in when a crate of the closure names it), pushed onto
/// `out`. Remap substituted workspace edges from target rows to output indices.
fn toolchain_crates<'a>(
    view: ToolchainView<'a>,
    triple: &'a str,
    sys: blaze_unit_graph::Sysroot,
    all: &[blaze_toolchain::UnitRow<'a>],
    substitutions: &mut [usize],
    rust_std: bool,
    blaze: bool,
    rust_test: bool,
    out: &mut GuardedVec<'a, UnitCrate<'a>>,
) -> Result<(Sysroot, Option<usize>), UnitsError<'a>> using alloc: Alloc<'a> {
    let no_target = || UnitsError::NoTarget { triple };
    let test_unit = if rust_test { blaze_toolchain::test_unit(&view, triple, false) } else { None };
    let mut todo = GuardedVec::from_iter_in([idx(sys.core.0), idx(sys.alloc.0)], alloc);
    todo.extend(substitutions.iter().copied().filter(|&u| u != usize::MAX));
    if rust_std {
        todo.push(idx(sys.std.0));
        if let Ok(pm) = usize::try_from(sys.proc_macro.0) {
            todo.push(pm);
        }
    }
    if blaze {
        todo.push(idx(sys.bstd.0));
    }
    if let Some(tu) = test_unit {
        todo.push(idx(tu.0));
    }
    let keep = toolchain_closure(all, todo)?;
    let kept = |row: &blaze_toolchain::UnitRow<'_>| row.kind == ToolchainKind::ProcMacro || (row.kind == ToolchainKind::Lib && !row.for_host);
    let first = out.len();
    let mut at_of = guard(Vec::from_elem(usize::MAX, all.len()), alloc);
    let mut n = 0;
    for (u, (row, &reachable)) in all.iter().zip(keep.iter()).enumerate() {
        if reachable && kept(row) {
            at_of.0[u] = first + n;
            n += 1;
        }
    }
    let at_of = at_of.0.as_slice();
    for slot in substitutions {
        if *slot != usize::MAX {
            *slot = *at_of.get(*slot).ok_or(UnitsError::MissingToolchainRow { index: *slot, rows: at_of.len() })?;
        }
    }
    let target_cfg = view.cfg(triple).ok_or_else(no_target)?;
    let mut cfg_base = guard(Vec::new(), alloc);
    cfg_base.0.extend_from_iter(target_cfg);
    cfg_base.0.extend_from_slice(PROFILE);
    let cfg_base = cfg_base.0.as_slice();
    let mut sysroot = Sysroot::default();
    let mut test_crate: Option<usize> = None;
    for (u, row) in all.iter().enumerate() {
        if at_of[u] == usize::MAX {
            continue;
        }
        let krate = view.krate(row.krate);
        let (edition, implicit) = toolchain_edition(krate.edition, row.kind)
            .map_err(|error| UnitsError::ToolchainEdition { krate: krate.lib, written: krate.edition, error })?;
        let proc_macro = row.kind == ToolchainKind::ProcMacro;
        let unit = u32::try_from(u).map_err(|_| UnitsError::IndexOverflow { krate: krate.lib, index: u })?;
        let base = numbered("/toolchain/", unit, alloc);
        // A tree crate's pack paths start with its directory; a registry crate's do not.
        let mut root = GuardedString::from_str_in(base.as_str(), alloc);
        if !krate.dir.is_empty() && !row.root.starts_with(krate.dir) {
            root.push_str(krate.dir);
            root.push_str("/");
        }
        root.push_str(row.root);
        let mut deps = GuardedVec::new_in(alloc);
        if !proc_macro {
            for (name, d) in row.deps() {
                let to = at_of[idx(d)];
                if to == usize::MAX {
                    let dep = &all[idx(d)];
                    return Err(UnitsError::DependencyNotKept {
                        krate: krate.lib,
                        kind: "lib",
                        dep: name,
                        dep_kind: toolchain_kind_name(dep.kind),
                        dep_for_host: dep.for_host,
                    });
                }
                deps.push((name, to));
            }
        }
        let mut features = GuardedVec::new_in(alloc);
        features.extend(toolchain_features(triple, &krate, row));
        let mut cfg = GuardedVec::with_capacity_in(cfg_base.len() + features.len() + 1, alloc);
        cfg.extend(cfg_base.iter().copied());
        cfg.extend(features.iter().map(|f| ("feature", Some(*f))));
        if krate.role == Role::Library && krate.lib == "test" && !row.for_host {
            // library/test/build.rs:10 emits `cargo:rustc-cfg=enable_unstable_features` on nightly.
            cfg.push(("enable_unstable_features", None));
            test_crate = Some(at_of[u]);
        }
        let id = Some(CrateId(u32::try_from(at_of[u]).map_err(|_| UnitsError::IndexOverflow { krate: krate.lib, index: at_of[u] })?));
        if !row.for_host {
            match krate.role {
                Role::Core => sysroot.core = id,
                Role::Alloc => sysroot.alloc = id,
                Role::Std => sysroot.std = id,
                Role::ProcMacro => sysroot.proc_macro = id,
                Role::Bstd => sysroot.bstd = id,
                Role::Library | Role::Blaze | Role::Registry => {}
            }
        }
        let key = toolchain_unit_hasher(&krate.pack, row.kind, krate.edition, features.iter().copied());
        out.push(UnitCrate {
            name: krate.lib,
            origin: Origin::Toolchain { unit, krate: row.krate },
            key: CrateItemKey(key.finish()),
            edition,
            implicit,
            root,
            shown_from: base,
            seen: SeenRoot::Package,
            features,
            deps,
            cfg,
            build_script: false,
            #[cfg(feature = "build-script")]
            script: None,
        });
    }
    Ok((sysroot, test_crate))
}

/// Diagnostic names group multiple kinds under "test". Keys must distinguish them.
fn unit_kind_tag(kind: &UnitKind<'_>) -> u8 {
    match kind {
        UnitKind::Lib => 1,
        UnitKind::ProcMacro => 2,
        UnitKind::Bin(_) => 3,
        UnitKind::BuildScript => 4,
        UnitKind::Test { bin: None } => 5,
        UnitKind::Test { bin: Some(_) } => 6,
        UnitKind::IntegrationTest(_) => 7,
        UnitKind::Example(_) => 8,
        UnitKind::Bench(_) => 9,
    }
}

fn syntax_edition_tag(e: edition::Edition) -> u8 {
    match e {
        edition::Edition::Edition2015 => 0,
        edition::Edition::Edition2018 => 1,
        edition::Edition::Edition2021 => 2,
        edition::Edition::Edition2024 => 3,
    }
}

/// The package, target, full edition, side and features of one workspace unit.
fn unit_key(u: &Unit<'_>, source: &str) -> CrateItemKey using alloc: Alloc<'_> {
    let mut bytes = guard(Vec::new(), alloc);
    let (bin, harness) = match &u.kind {
        // A binary's test unit is keyed by its binary too: two of one package are two crates.
        UnitKind::Bin(name) | UnitKind::Test { bin: Some(name) } => (name.as_str(), 0u8),
        // Two integration tests (or examples, benches) of one package are two crates, and
        // toggling `harness` changes whether `cfg(test)` and the test runner are injected.
        UnitKind::IntegrationTest(x) | UnitKind::Example(x) | UnitKind::Bench(x) => (x.name.as_str(), u8::from(x.harness)),
        UnitKind::Lib | UnitKind::ProcMacro | UnitKind::BuildScript | UnitKind::Test { bin: None } => ("", 0u8),
    };
    bytes.0.push(unit_kind_tag(&u.kind));
    bytes.0.push(harness);
    for part in [u.name.as_str(), u.crate_name.as_str(), u.version.as_str(), source, bin, u.root.as_str()] {
        bytes.0.extend_from_slice(part.as_bytes());
        bytes.0.push(0);
    }
    bytes.0.push(syntax_edition_tag(u.edition.syntax));
    bytes.0.extend_from_slice(u.edition.blaze.map_or("", edition::BlazeEdition::manifest).as_bytes());
    bytes.0.push(0);
    bytes.0.push(u8::from(u.for_host));
    for f in u.features.iter() {
        bytes.0.extend_from_slice(f.as_bytes());
        bytes.0.push(0);
    }
    CrateItemKey(ContentId::of("blaze workspace unit 2", bytes.0.as_slice()))
}

/// `prefix` followed by `n` and a `/`.
fn numbered<'a>(prefix: &str, n: u32, alloc: Alloc<'a>) -> GuardedString<'a> {
    let mut out = GuardedString::from_str_in(prefix, alloc);
    // Writing to a `String` cannot fail.
    let _ = write!(out, "{n}/");
    out
}

/// `base` (ending in `/`) joined with `root`, its `.` and `..` taken out by text; `None` when a
/// `..` leaves `base`.
fn joined_root<'a>(base: &str, root: &str) -> Option<GuardedString<'a>> using alloc: Alloc<'a> {
    let mut parts = guard(Vec::new(), alloc);
    for part in root.split('/') {
        match part {
            "" | "." => {}
            ".." => {
                parts.0.pop()?;
            }
            other => parts.0.push(other),
        }
    }
    let mut out = GuardedString::from_str_in(base, alloc);
    for (i, part) in parts.0.iter().enumerate() {
        if i > 0 {
            out.push_str("/");
        }
        out.push_str(part);
    }
    Some(out)
}

/// A Rust edition as the item layer names it.
pub fn edition_of(e: edition::Edition) -> Edition {
    match e {
        edition::Edition::Edition2015 => Edition::E2015,
        edition::Edition::Edition2018 => Edition::E2018,
        edition::Edition::Edition2021 => Edition::E2021,
        edition::Edition::Edition2024 => Edition::E2024,
    }
}

/// Features of a pinned toolchain unit, used for both cfg and the unit key.
/// The ARM64 PE writer binds DLL imports directly. Select the sysroot's own
/// raw-dylib bindings in std and its windows-link shim, even on shelves cut
/// with the default import-library bindings. No new dependency is required.
pub fn toolchain_features<'a>(
    triple: &str,
    krate: &blaze_toolchain::CrateRow<'_>,
    row: &blaze_toolchain::UnitRow<'a>,
) -> impl Iterator<Item = &'a str> + use<'a> {
    const RAW: &str = "windows_raw_dylib";
    let add_raw = triple == "aarch64-pc-windows-msvc"
        && row.kind == ToolchainKind::Lib
        && !row.for_host
        && (krate.role == Role::Std || (krate.role == Role::Library && krate.lib == "windows_link" && krate.dir == "windows_link"))
        && !row.features().any(|f| f == RAW);
    row.features().chain(add_raw.then_some(RAW))
}

/// Common prefix for toolchain unit keys. A pack can serve multiple manifest rows.
/// Keep the full edition because Rust and Blaze can share syntax but differ in prelude.
pub fn toolchain_unit_hasher<'a>(
    pack: &[u8; 32],
    kind: ToolchainKind,
    written: &str,
    features: impl Iterator<Item = &'a str>,
) -> blaze_ids::Hasher {
    let mut key = blaze_ids::Hasher::new("blaze toolchain unit 2");
    let tag = match kind {
        ToolchainKind::Lib => 1,
        ToolchainKind::ProcMacro => 2,
        ToolchainKind::BuildScript => 3,
    };
    key.update(pack).update(&[tag]).part(written.as_bytes());
    for feature in features {
        key.update(&[1]).part(feature.as_bytes());
    }
    key.update(&[0]);
    key
}

/// The parser uses the underlying Rust syntax. The prelude and extensions depend on
/// the full package edition and the unit kind, independently of the row's sysroot edges.
pub fn toolchain_edition(written: &str, kind: ToolchainKind) -> Result<(Edition, Implicit), edition::NoEdition> {
    let package = PackageEdition::of_manifest(written)?;
    let kind = match kind {
        ToolchainKind::Lib => UnitKind::Lib,
        ToolchainKind::ProcMacro => UnitKind::ProcMacro,
        ToolchainKind::BuildScript => UnitKind::BuildScript,
    };
    Ok((edition_of(package.syntax), implicit(package, &kind)))
}

fn kind_name(kind: &UnitKind<'_>) -> &'static str {
    match kind {
        UnitKind::Lib => "lib",
        UnitKind::ProcMacro => "proc-macro",
        UnitKind::Bin(_) => "bin",
        UnitKind::BuildScript => "build script",
        UnitKind::Test { .. } | UnitKind::IntegrationTest(_) => "test",
        UnitKind::Example(_) => "example",
        UnitKind::Bench(_) => "bench",
    }
}

fn toolchain_kind_name(kind: ToolchainKind) -> &'static str {
    match kind {
        ToolchainKind::Lib => "lib",
        ToolchainKind::ProcMacro => "proc-macro",
        ToolchainKind::BuildScript => "build script",
    }
}
