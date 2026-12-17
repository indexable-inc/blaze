//! The unit graph: which crates a request compiles, and with which features and cfgs, by
//! cargo's documented rules, without running cargo (docs/plan/design/units.md).
//!
//! A *unit* is one crate compiled once: a package's library, proc macro, binary, build script or
//! test harness, for the target or for the host, with one feature set. A package appears once
//! per distinct configuration (its library for the target and again for the host when resolver
//! 2 gives the host other features).
//!
//! The function is sans-IO ([`Resolution`]): it is handed the lock ([`blaze_manifest::lock`]),
//! the workspace members' facts, two platform descriptions and the [`Ask`]; each
//! [`Resolution::pass`] answers [`Pass::Need`] with the locked packages whose manifests it must
//! read next, which the driver answers with [`Resolution::package`] (`None`: the manifest is not
//! on disk, never guessed); at the end, [`Pass::Done`] with the whole graph, or
//! [`Pass::Partial`] when a manifest it reached was answered `None`: a [`PartialGraph`] names
//! the missing packages and holds no units, so nothing compiles a graph that lacks a
//! dependency (docs/plan/design/states.md, 35).
//!
//! ```compile_fail
//! // A partial graph has no units to compile.
//! fn units<'a>(partial: &blaze_unit_graph::PartialGraph<'a>) -> usize {
//!     partial.units().len()
//! }
//! ```
//!
//! ```compile_fail
//! // A whole graph holds no "unavailable" list: a graph that lacks a package is not one.
//! fn lacking<'a>(graph: &blaze_unit_graph::UnitGraph<'a>) -> usize {
//!     graph.unavailable.len()
//! }
//! ```
//!
//! # The rules (the specification)
//!
//! Each with its source in the Cargo Book (doc.rust-lang.org/cargo/reference/).
//!
//! 1. **Feature values** ("Features", "The `[features]` section", "Dependency features"). A
//!    feature lists values: `"f"` turns on feature `f` of the same package; `"dep:x"` turns on
//!    the optional dependency `x`; `"x/f"` turns on dependency `x` (when optional) and its
//!    feature `f`, and also the package's feature named `x` when there is one; `"x?/f"` turns on
//!    feature `f` of `x` only if `x` is on for another reason, and never turns `x` on.
//! 2. **Optional dependencies** ("Optional dependencies"). Each optional dependency `x` makes an
//!    implicit feature `x = ["dep:x"]`, unless some feature names `dep:x`, in every edition (the
//!    removal once proposed for 2024 did not ship; tempo, edition 2024, asks for one).
//!    blaze-manifest's layout adds them.
//! 3. **Defaults** ("The `default` feature", "Dependency features"). The feature `default` is
//!    on unless `default-features = false` on that dependency entry, or `--no-default-features`
//!    for a root. One entry anywhere with defaults on turns them on (features are unified).
//! 4. **Command line** ("Command-line feature options"). `--features f` turns on `f` of each
//!    root that has it; `--features p/f` feature `f` of root `p`, or of the dependency `p` of a
//!    root; `--all-features` every feature of each root; `--no-default-features` drops the
//!    roots' `default`. A feature no root has is an error.
//! 5. **Unification** ("Feature unification"). A package's features are the union of all that
//!    ask for it, in one namespace per resolver rule 6 gives.
//! 6. **Resolver versions** ("Dependency Resolution", "Feature resolver version 2"; "Resolver
//!    versions"). Resolver 1: one namespace; every dependency of every kind and platform counts,
//!    dev-dependencies of members included. Resolver 2 and 3: build-dependencies and proc macros,
//!    and all they depend on, get a namespace of their own (the host's); a target-specific
//!    dependency counts only where its platform matches (the host's for the host side and for
//!    build-dependencies); dev-dependencies count only when a target that needs them (tests) is
//!    built, and then for the whole build: features are resolved once per invocation, so a
//!    dev-dependency's features unify with the normal dependency of the same package for every
//!    target unit of that build (the library's unit as well as its test harness), and never
//!    reach the host's namespace unless the dev-dependency is itself a proc macro. A dependency
//!    `x` listed both as an optional normal dependency and as a dev-dependency is on in the
//!    test units through the dev entry even when the optional entry is off, and `x?/f` then
//!    turns `f` on (the dev entry is not optional, so nothing waits). The default: `workspace.resolver` (or the root package's `package.resolver`), else
//!    edition 2024: 3, 2021: 2, earlier: 1; a virtual workspace without it: 1 ("Workspaces",
//!    "The resolver setting"). Resolver 3 changes only version selection, which the lock holds.
//! 7. **Platform-specific dependencies** ("Specifying Dependencies", "Platform specific
//!    dependencies"). `[target.<triple>.dependencies]` hold for that target name;
//!    `[target.'cfg(..)'.dependencies]` where the predicate holds on the platform's cfgs.
//! 8. **Dependency kinds** ("Specifying Dependencies", "Development dependencies", "Build
//!    dependencies"). A library or binary depends on `[dependencies]`; a build script on
//!    `[build-dependencies]`, built for the host; a test on both `[dependencies]` and
//!    `[dev-dependencies]`. A binary also depends on its own package's library. Only a workspace
//!    member's dev-dependencies are read (a published package's are not in the lock).
//! 9. **Renamed dependencies** ("Renaming dependencies in Cargo.toml"). `key = { package = "p" }`
//!    is called `key` (with `-` as `_`) in code and in feature values; otherwise the extern
//!    name is the library's crate name.
//! 10. **Which package an entry is** ("Overriding Dependencies": `[patch]`, `[replace]"; "The
//!    lock file"). The lock holds the package a patch or replacement chose under its own source,
//!    and lists it among the dependent's dependencies; an entry is the locked dependency of that
//!    name, and of two, the one whose source kind and requirement fit.
//! 11. **Workspaces** ("Workspaces", "The `dependencies` table", "Inheriting a dependency from a
//!    workspace"). `workspace = true` entries take the workspace's source and its features, with
//!    their own `features` added; the layout resolves the inheritance.
//! 12. **Build scripts and `links`** ("Build Scripts"). A package with `build.rs` (or `build =
//!    "path"`) has a build script unit, built for the host with the package's features of that
//!    side and its build-dependencies; its outputs (`cargo::rustc-cfg`) join the unit later.
//!    `links` is carried for that later step.
//! 13. **cfgs** ("Features": "`feature = \"..\"`"; "Profiles": `debug-assertions`; "Conditional
//!    compilation" in the Reference). A unit's cfg set is its platform's atoms, a
//!    `feature = "f"` per feature on, `debug_assertions` (check builds the dev profile), `test`
//!    for a test unit, and `proc_macro` for a proc macro.
//!
//! # The output, and features as conditions
//!
//! [`UnitGraph::units`] is sorted by package (name, version, source), kind and configuration;
//! [`UnitId`]s are positions in it and dependencies are sorted by extern name, so two runs write
//! equal bytes (rule 25). Each unit holds its features as a sorted list: one configuration.
//! To check every configuration at once (blaze-cond), a unit's features become a condition over
//! feature variables instead: rule 1 to 5 turn into implications between a package's feature
//! variables (`a -> b`, `a -> dep_x`, `a & dep_x -> x.f`), and the unit's features become the
//! decision diagram of what they force under the asked roots; the walk stays, and what changes
//! is that a set grows by an implication rather than a bit.
//!
//! # What `blaze check` asks
//!
//! `blaze check` checks every workspace member, every target (library, binaries, the library's
//! and each binary's test harness, integration tests, examples, benches) with dev-dependencies
//! on and unified into the one build: cargo's `cargo check --workspace --all-targets`
//! (`Ask { roots: every member, tests: true }`, blaze-cli engine_check.rs).
//!
//! # Not covered
//!
//! Profiles beyond check's dev profile; artifact dependencies; registries that need a login;
//! `-Z` features.

#![no_std]
#![deny(unsafe_code)]
#![feature(allocator_api)]
#![feature(register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![deny(blaze::std_use)]

pub mod cfg_matrix;
mod extra;
pub mod implicit;
pub mod input;
mod resolve;
pub mod record;
pub mod sources;

#[cfg(test)]
mod tests;

use core::fmt;

use blaze_manifest::lock::LockId;
use blaze_own::cap::Vec as CapVec;
use blaze_own::{Alloc, DropWith, String, replace_linear};
use edition::PackageEdition;

/// A package's `CARGO_PKG_*` metadata and `-Z bindeps` artifact specs: their home is blaze-manifest's layout.
pub use blaze_manifest::layout::{ArtifactKind, ArtifactSpec, DepKind, PackageMeta, PackageMetaVars};
pub use cfg_matrix::{
    CfgAtomSpec, CfgConstraints, CfgImplication, CfgMatrixError, CfgMatrixPlan, CfgSlice,
    OwnedCfgAtom, UnreachableCfg, plan_cfg_matrix,
};
pub use extra::{Extra, ExtraUnit};
pub use implicit::{Implicit, Prelude, StdIs, Sysroot, ToolchainUnit, implicit};
pub use input::{Ask, Bin, CfgAtom, Dep, DepSource, FeatureDef, FeatureValue, HostFeatureSide, HostUnitAsk, HostUnitKind, Lib, NoResolver, OutsidePatch, Package, Platform, Resolver, TargetDesc};
pub use resolve::{Resolution, ignores_profile_panic};
pub use sources::{ExternalRecords, Open, Records, SourceError, StoreSources};

/// Text in the caller's allocator.
pub type Text<'a> = String<Alloc<'a>>;

use scoped::Scoped;

// A partially constructed linear value must keep its grant through every
// fallible operation. Only consuming the owner or dropping it empties the slot.
mod scoped {
    use blaze_own::{Alloc, DropWith, take_option};
    use core::ops::{Deref, DerefMut};

    pub(super) struct Scoped<'a, T: DropWith<Alloc<'a>>>(Option<T>, Alloc<'a>);

    impl<'a, T: DropWith<Alloc<'a>>> Scoped<'a, T> {
        pub(super) fn new(#[blaze::consumes] value: T, alloc: Alloc<'a>) -> Self {
            Self(Some(value), alloc)
        }

        pub(super) fn into_inner(mut self) -> T {
            let Some(value) = take_option(&mut self.0) else { unreachable!() };
            value
        }
    }

    impl<'a, T: DropWith<Alloc<'a>>> Drop for Scoped<'a, T> {
        fn drop(&mut self) {
            if let Some(value) = take_option(&mut self.0) {
                value.drop_with(self.1);
            }
        }
    }

    impl<'a, T: DropWith<Alloc<'a>>> Deref for Scoped<'a, T> {
        type Target = T;

        fn deref(&self) -> &T {
            let Some(value) = &self.0 else { unreachable!() };
            value
        }
    }

    impl<'a, T: DropWith<Alloc<'a>>> DerefMut for Scoped<'a, T> {
        fn deref_mut(&mut self) -> &mut T {
            let Some(value) = &mut self.0 else { unreachable!() };
            value
        }
    }
}

/// A guarded column of ordinary Drop values, including other guarded columns.
/// The grant travels with the column across returns and partial passes. A stored
/// fn(T) cleanup would make borrowed graph data invariant in its lifetime.
pub struct Scratch<'a, T> {
    values: CapVec<T>,
    alloc: Alloc<'a>,
}

impl<T> Drop for Scratch<'_, T> {
    fn drop(&mut self) {
        replace_linear(&mut self.values, CapVec::new()).drop_with(self.alloc);
    }
}

/// Start an empty graph column bound to its teardown grant.
pub fn scratch<'a, T>(alloc: Alloc<'a>) -> Scratch<'a, T> {
    Scratch { values: CapVec::new(), alloc }
}

const MAX_INITIAL_CAPACITY: usize = 4096;

fn scratch_capacity<'a, T>(capacity: usize, alloc: Alloc<'a>) -> Scratch<'a, T> {
    // Manifest and lock lengths are hints. Grow beyond the initial reservation
    // only as entries are inserted.
    with alloc = alloc {
        Scratch { values: CapVec::with_capacity(capacity.min(MAX_INITIAL_CAPACITY)), alloc }
    }
}

fn try_scratch_capacity<'a, T>(capacity: usize, alloc: Alloc<'a>) -> Result<Scratch<'a, T>, blaze_own::AllocFailure> {
    with alloc = alloc {
        Ok(Scratch { values: CapVec::try_with_capacity(capacity)?, alloc })
    }
}

impl<'a, T> Scratch<'a, T> {
    /// Collect a column using the grant that will release it.
    pub fn from_iter(values: impl IntoIterator<Item = T>) -> Self using alloc: Alloc<'a> {
        let mut column = scratch(alloc);
        column.extend_from_iter(values);
        column
    }

    fn alloc(&self) -> Alloc<'a> {
        self.alloc
    }

    fn values_mut(&mut self) -> &mut CapVec<T> {
        &mut self.values
    }

    pub fn as_slice(&self) -> &[T] {
        self.values.as_slice()
    }

    pub fn as_mut_slice(#[blaze::consumes] &mut self) -> &mut [T] {
        self.values_mut().as_mut_slice()
    }

    // Permute the guarded elements in place without transferring any ownership.
    fn sort_unstable_by(#[blaze::consumes] &mut self, compare: impl FnMut(&T, &T) -> core::cmp::Ordering) {
        self.as_mut_slice().sort_unstable_by(compare);
    }

    pub fn len(&self) -> usize {
        self.as_slice().len()
    }

    pub fn is_empty(&self) -> bool {
        self.as_slice().is_empty()
    }

    pub fn iter(&self) -> core::slice::Iter<'_, T> {
        self.as_slice().iter()
    }

    pub fn iter_mut(#[blaze::consumes] &mut self) -> core::slice::IterMut<'_, T> {
        self.as_mut_slice().iter_mut()
    }

    pub fn get(&self, index: usize) -> Option<&T> {
        self.as_slice().get(index)
    }

    /// Transfer the buffer to another owner bound to this same grant.
    fn into_inner(mut self) -> CapVec<T> {
        replace_linear(&mut self.values, CapVec::new())
    }

    /// Hand the column's allocation to a consumer that owns its allocator handle.
    /// `blaze-cli/src/graph.rs::hand_graph` calls `bytes.into_vec().into_global()`
    /// to verify heap provenance and transfer the record without copying it.
    /// Returning a bare CapVec would lose the grant needed by that caller.
    #[expect(unsafe_code, reason = "transfer the CapVec buffer to Vec with its original grant")]
    pub fn into_vec(self) -> blaze_own::Vec<T, Alloc<'a>> {
        let alloc = self.alloc;
        let (ptr, len, cap) = self.into_inner().into_raw_parts();
        // SAFETY: Scratch allocates and grows only with self.alloc, using the same
        // Layout::array::<T>(cap) as RawBuf. Both use aligned dangling pointers
        // for zero capacity and ZSTs (RawBuf normalizes ZST capacity to usize::MAX).
        // Replacement leaves Drop an empty vector. into_raw_parts transfers the sole
        // buffer and its initialized 0..len prefix (len <= cap) without freeing either.
        unsafe { blaze_own::Vec::from_raw_parts_in(ptr, len, cap, alloc) }
    }

    /// Append a value with the column's own grant.
    pub fn push(&mut self, value: T) {
        with alloc = self.alloc { self.values_mut().push(value); }
    }

    /// Drop all values while retaining the column's capacity.
    pub fn clear(&mut self) {
        self.values_mut().clear();
    }

    /// Keep matching values in their original order.
    pub fn retain(&mut self, mut keep: impl FnMut(&T) -> bool) {
        self.values_mut().retain_mut(|item| keep(item));
    }

    fn remove_swap(&mut self, index: usize) -> T {
        self.values_mut().remove_swap(index)
    }

    fn resize(&mut self, len: usize, value: T)
    where
        T: Clone,
    {
        with alloc = self.alloc { self.values_mut().resize(len, value); }
    }

    fn extend_from_iter(&mut self, values: impl IntoIterator<Item = T>) {
        with alloc = self.alloc { self.values_mut().extend_from_iter(values); }
    }

    fn extend_from_slice(&mut self, values: &[T])
    where
        T: Clone,
    {
        with alloc = self.alloc { self.values_mut().extend_from_slice(values); }
    }

    /// Keep the first value of each consecutive run of equal values.
    pub fn dedup(&mut self)
    where
        T: PartialEq,
    {
        self.dedup_by(|a, b| a == b);
    }

    fn dedup_by(&mut self, mut same: impl FnMut(&T, &T) -> bool) {
        let values = self.as_mut_slice();
        let mut kept = 0usize;
        for i in 0..values.len() {
            let previous = values.get(..kept).and_then(|prefix| prefix.last());
            if let Some((current, last)) = values.get(i).zip(previous) {
                if same(current, last) {
                    continue;
                }
            }
            // At most one value kept per prior iteration, so kept <= i < len.
            values.swap(kept, i);
            kept += 1;
        }
        self.values_mut().truncate(kept);
    }
}

impl<T, I: core::slice::SliceIndex<[T]>> core::ops::Index<I> for Scratch<'_, T> {
    type Output = I::Output;

    fn index(&self, index: I) -> &Self::Output {
        core::ops::Index::index(self.as_slice(), index)
    }
}

impl<T, I: core::slice::SliceIndex<[T]>> core::ops::IndexMut<I> for Scratch<'_, T> {
    fn index_mut(&mut self, index: I) -> &mut Self::Output {
        core::ops::IndexMut::index_mut(self.as_mut_slice(), index)
    }
}

impl<T: Clone> Clone for Scratch<'_, T> {
    fn clone(&self) -> Self {
        let alloc = self.alloc();
        let mut copy = scratch_capacity(self.len(), alloc);
        copy.extend_from_slice(self.as_slice());
        copy
    }
}

impl<T: fmt::Debug> fmt::Debug for Scratch<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_slice(), f)
    }
}

impl<T: PartialEq> PartialEq for Scratch<'_, T> {
    fn eq(&self, other: &Self) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl<T: Eq> Eq for Scratch<'_, T> {}

/// Graph fixtures store the formatted string with its allocator grant.
#[cfg(test)]
#[track_caller]
pub(crate) fn format_cap<'a>(alloc: Alloc<'a>, args: fmt::Arguments<'_>) -> Text<'a> {
    blaze_own::text::format(alloc, args)
}

#[cfg(test)]
#[track_caller]
pub(crate) fn must_ok<T, E: fmt::Debug>(result: Result<T, E>, msg: &str) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("{msg}: {error:?}"),
    }
}

#[cfg(test)]
#[track_caller]
pub(crate) fn must_err<T: fmt::Debug, E>(result: Result<T, E>, msg: &str) -> E {
    match result {
        Err(error) => error,
        Ok(value) => panic!("{msg}: unexpected success: {value:?}"),
    }
}

#[cfg(test)]
#[track_caller]
pub(crate) fn must_some<T>(value: Option<T>, msg: &str) -> T {
    match value {
        Some(value) => value,
        None => panic!("{msg}"),
    }
}

/// Index into the small test fixture world.
#[cfg(test)]
fn low_u32(value: usize) -> u32 {
    must_ok(u32::try_from(value), "fixture index fits in u32")
}

/// A unit: its position in [`UnitGraph::units`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct UnitId(pub u32);

impl UnitId {
    pub fn index(self) -> usize {
        // An unrepresentable ID must stay outside every valid slice.
        usize::try_from(self.0).unwrap_or(usize::MAX)
    }
}

/// What a pass gives.
pub enum Pass<'a> {
    /// The locked packages whose facts are needed next (sorted).
    Need(Scratch<'a, LockId>),
    /// The graph, whole: every package it reached was read.
    Done(UnitGraph<'a>),
    /// No graph: packages it reached have no manifest. The caller refuses, naming them.
    Partial(PartialGraph<'a>),
}

/// A resolution that reached packages whose manifests were answered `None`: the missing
/// packages, sorted, each once, never empty. It offers no units: a graph without a dependency
/// is not compiled (states.md, 35).
#[derive(Debug)]
pub struct PartialGraph<'a> {
    missing: Scratch<'a, LockId>,
}

impl<'a> PartialGraph<'a> {
    /// `missing` sorted and deduplicated; `None` when it is empty (the graph is whole).
    pub(crate) fn of(mut missing: Scratch<'a, LockId>) -> Option<PartialGraph<'a>> {
        missing.as_mut_slice().sort_unstable();
        missing.dedup();
        (!missing.is_empty()).then_some(PartialGraph { missing })
    }

    /// The packages whose manifests are missing: sorted, each once, at least one.
    pub fn missing(&self) -> &[LockId] {
        self.missing.as_slice()
    }
}

/// Which target of a package a unit compiles.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum UnitKind<'a> {
    Lib,
    ProcMacro,
    Bin(Text<'a>),
    BuildScript,
    /// The test harness of the library (`bin: None`) or of a binary.
    Test { bin: Option<Text<'a>> },
    /// An integration test: `tests/<name>.rs`, `tests/<name>/main.rs` or a `[[test]]` table.
    IntegrationTest(ExtraUnit<'a>),
    /// An example: `examples/..` or an `[[example]]` table.
    Example(ExtraUnit<'a>),
    /// A bench: `benches/..` or a `[[bench]]` table.
    Bench(ExtraUnit<'a>),
}

/// A dependency of a unit: the name the code calls it by, and the unit.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct UnitDep<'a> {
    pub name: Text<'a>,
    pub unit: UnitId,
}

/// One crate compiled once.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Unit<'a> {
    pub package: LockId,
    /// The package's name.
    pub name: Text<'a>,
    pub version: Text<'a>,
    pub kind: UnitKind<'a>,
    /// Built for the host (a build script, a proc macro, or what they depend on).
    pub for_host: bool,
    /// Which feature namespace side (`Target` vs `Host`) this unit's features were resolved in:
    /// `Target` for target-side units, build scripts serving target-side units, and resolver 1
    /// unified units; `Host` for host-side units (proc macros, build-deps, and build scripts
    /// serving them) under resolver 2/3 and `Host`-side roots of [`Resolution::for_host_units`].
    pub feature_side: HostFeatureSide,
    pub edition: PackageEdition,
    /// The crate's name.
    pub crate_name: Text<'a>,
    /// The root source file, relative to the package's directory.
    pub root: Text<'a>,
    /// Sorted.
    pub features: Scratch<'a, Text<'a>>,
    /// Sorted: the platform's atoms, the features, and `debug_assertions`, `test`, `proc_macro`.
    pub cfg: Scratch<'a, CfgAtom<'a>>,
    /// Sorted by name.
    pub deps: Scratch<'a, UnitDep<'a>>,
    /// The package's build script, whose outputs (cfgs, env) join this unit when it has run.
    pub build_script: Option<UnitId>,
    /// The package's `links` (a build script's `CARGO_MANIFEST_LINKS`, and the `DEP_<LINKS>_*`
    /// its dependents' build scripts are given).
    pub links: Option<Text<'a>>,
}

/// The graph a request compiles: whole, every package it reached read ([`Pass::Partial`] is
/// the one that is not).
pub struct UnitGraph<'a> {
    pub units: Scratch<'a, Unit<'a>>,
    pub resolver: Resolver,
    /// Each package of a unit with its `[package]` metadata (`CARGO_PKG_*`, blaze-manifest
    /// meta.rs), sorted by id, each id once. A package with no row is one whose metadata this
    /// graph does not know: a crate of it reads those variables refused by name, never `""`.
    pub meta: Scratch<'a, (LockId, PackageMeta<'a>)>,
    /// The roots' targets the request leaves out by their `required-features`, sorted by
    /// (package, kind, name), each once: no unit, and a note each (rule 3: never left out
    /// quietly). In the record, so `run --example x` can say why `x` is not there.
    pub left_out: Scratch<'a, LeftOut<'a>>,
}

/// What kind of target a [`LeftOut`] is.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum LeftOutKind {
    Bin,
    Test,
    Example,
    Bench,
}

impl LeftOutKind {
    /// As the manifest's table names it (`[[bin]]`, `[[test]]`, `[[example]]`, `[[bench]]`).
    pub fn table(self) -> &'static str {
        match self {
            LeftOutKind::Bin => "bin",
            LeftOutKind::Test => "test",
            LeftOutKind::Example => "example",
            LeftOutKind::Bench => "bench",
        }
    }
}

/// A root's target with no unit because entries of its `required-features` are off (the Cargo
/// Book, "Cargo Targets", "The `required-features` field": "The `required-features` field
/// specifies which features the target needs in order to be built. If any of the required
/// features are not enabled, the target will be skipped.").
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct LeftOut<'a> {
    pub package: LockId,
    /// The package's name (a unit's `name`), for the note.
    pub package_name: Text<'a>,
    pub kind: LeftOutKind,
    /// The target's name.
    pub name: Text<'a>,
    /// The entries of its `required-features` that are off, sorted, each once, never empty:
    /// a feature of the package (`bench`) or `dep/feature` as written.
    pub off: Scratch<'a, Text<'a>>,
}

impl fmt::Display for LeftOut<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "the {} target `{}` of package `{}` is skipped: its required feature", self.kind.table(), self.name, self.package_name)?;
        f.write_str(if self.off.len() == 1 { " " } else { "s " })?;
        for (i, feature) in self.off.iter().enumerate() {
            write!(f, "{}`{feature}`", if i == 0 { "" } else { ", " })?;
        }
        f.write_str(if self.off.len() == 1 { " is" } else { " are" })?;
        f.write_str(" not enabled (the Cargo Book, \"The `required-features` field\": \"If any of the required features are not enabled, the target will be skipped.\")")
    }
}

impl<'a> UnitGraph<'a> {
    /// The metadata of `package`, when the graph knows it ([`UnitGraph::meta`]).
    pub fn meta_of(&self, package: LockId) -> Option<&PackageMeta<'a>> {
        let Ok(at) = self.meta.as_slice().binary_search_by(|(id, _)| id.cmp(&package)) else {
            return None;
        };
        self.meta.get(at).map(|(_, meta)| meta)
    }

    /// The feature namespace side of a host-executed unit (`BuildScript` or `ProcMacro`) in this
    /// graph, preserving separate target-side vs host-side build-script feature namespaces when
    /// resolver 2/3 builds the same package for both target and host with distinct features.
    pub fn host_unit_side(&self, unit: UnitId) -> HostFeatureSide {
        let Some(u) = self.units.get(unit.index()) else {
            return HostFeatureSide::Host;
        };
        if u.kind != UnitKind::BuildScript {
            return HostFeatureSide::Host;
        }
        u.feature_side
    }
}

/// Walk resolved units, not packages. A test can depend on a helper that uses the
/// plain library. Only an edge back into the current unit path closes a cycle.
/// Also reject dangling edges, returning the offending child ID for either error.
pub(crate) fn cycle(units: &[Unit<'_>], alloc: Alloc<'_>) -> Result<Option<UnitId>, blaze_own::AllocFailure> {
    use core::cell::Cell;

    #[derive(Clone, Copy)]
    enum Visit {
        Unseen,
        Active,
        Done,
    }
    let mut visits: Scratch<'_, Cell<Visit>> = try_scratch_capacity(units.len(), alloc)?;
    with alloc = alloc {
        visits.values_mut().try_resize(units.len(), Cell::new(Visit::Unseen))?;
    }
    let mut stack: Scratch<'_, (&Cell<Visit>, core::slice::Iter<'_, UnitDep<'_>>, Option<UnitId>)> = scratch(alloc);
    for (unit, root) in units.iter().zip(visits.iter()) {
        if matches!(root.get(), Visit::Done) {
            continue;
        }
        root.set(Visit::Active);
        with alloc = alloc {
            stack.values_mut().try_push((root, unit.deps.iter(), unit.build_script)).map_err(|refused| refused.why)?;
        }
        while let Some((visit, deps, script)) = stack.as_mut_slice().last_mut() {
            let edge = deps.next().map(|dep| dep.unit).or_else(|| script.take());
            let Some(child) = edge else {
                visit.set(Visit::Done);
                // last_mut established a nonempty stack and this branch completes its top entry.
                let remaining = stack.len() - 1;
                stack.values_mut().truncate(remaining);
                continue;
            };
            let Some((unit, state)) = units.get(child.index()).zip(visits.get(child.index())) else {
                return Ok(Some(child));
            };
            match state.get() {
                Visit::Active => return Ok(Some(child)),
                Visit::Done => {}
                Visit::Unseen => {
                    state.set(Visit::Active);
                    with alloc = alloc {
                        stack.values_mut().try_push((state, unit.deps.iter(), unit.build_script)).map_err(|refused| refused.why)?;
                    }
                }
            }
        }
    }
    Ok(None)
}

/// Why no graph: each names the package and what of it.
#[derive(Debug)]
pub enum UnitError<'a> {
    /// A package or unit index exceeds the graph's representation.
    IndexOverflow(core::num::TryFromIntError),
    /// The resolver could not allocate its working data.
    Allocation(blaze_own::AllocFailure),
    /// A resolved unit depends on itself, directly or transitively.
    Cycle { package: Text<'a> },
    /// A supplied manifest belongs to a different package than its lock slot.
    PackageMismatch { id: LockId, locked: Text<'a>, supplied: Text<'a> },
    /// Numeric package IDs cannot be transferred between incompatible locks.
    IncompatibleLocks,
    /// Two definitions would give the same feature name distinct activation bits.
    DuplicateFeature { package: Text<'a>, feature: Text<'a> },
    /// A feature value names a feature the package lacks.
    NoSuchFeature { package: Text<'a>, feature: Text<'a>, asked_by: Text<'a> },
    /// A feature value names a dependency the package lacks.
    NoSuchDependency { package: Text<'a>, dep: Text<'a> },
    /// A `--features` entry no root has.
    NoRootHasFeature { feature: Text<'a> },
    /// The lock lists no package for a dependency entry.
    NotLocked { package: Text<'a>, dep: Text<'a> },
    /// The lock lists two packages that fit a dependency entry.
    AmbiguousLock { package: Text<'a>, dep: Text<'a> },
    /// A dependency's version requirement does not parse.
    Requirement { package: Text<'a>, dep: Text<'a>, req: Text<'a> },
    /// A `[target.'cfg(..)']` predicate does not parse.
    Platform { package: Text<'a>, platform: Text<'a>, error: blaze_cond::ParseError },
    /// A root was not answered with its facts.
    RootUnanswered { root: LockId },
    /// A dependency the graph reaches is by `path` to a directory outside the folder the
    /// layout reads the workspace under (`path` as `package`'s manifest writes it,
    /// [`DepSource::OutsideAnchor`]), and nothing answered the lock entry it names: the
    /// layout found that package nowhere it can read.
    PathOutsideAnchor { package: Text<'a>, dep: Text<'a>, path: Text<'a> },
    /// A selected unit depends on a `-Z bindeps` artifact dependency (`artifact = ...`), which
    /// blaze does not build yet. Unrelated workspace members still resolve and build cleanly;
    /// only a graph reaching this edge fails narrowly, naming the crate, dependency, and kind.
    ArtifactDependency { package: Text<'a>, dep: Text<'a>, kind: DepKind, artifact: ArtifactSpec<'a> },
}

impl fmt::Display for UnitError<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            UnitError::IndexOverflow(error) => write!(f, "unit graph index out of range: {error}"),
            UnitError::Allocation(error) => write!(f, "unit graph allocation failed: {error}"),
            UnitError::Cycle { package } => write!(f, "cyclic unit dependency involving package `{package}`"),
            UnitError::PackageMismatch { id, locked, supplied } => {
                write!(f, "lock entry {} names `{locked}`, but its manifest names `{supplied}`", id.0)
            }
            UnitError::IncompatibleLocks => f.write_str("cannot move package answers between different lock tables"),
            UnitError::DuplicateFeature { package, feature } => write!(f, "package `{package}` defines feature `{feature}` twice"),
            UnitError::NoSuchFeature { package, feature, asked_by } => {
                write!(f, "package `{package}` has no feature `{feature}` (asked by `{asked_by}`)")
            }
            UnitError::NoSuchDependency { package, dep } => write!(f, "package `{package}` has no dependency `{dep}` that a feature names"),
            UnitError::NoRootHasFeature { feature } => write!(f, "no package asked for has the feature `{feature}`"),
            UnitError::NotLocked { package, dep } => write!(f, "`{package}`'s dependency `{dep}` is not in Cargo.lock"),
            UnitError::AmbiguousLock { package, dep } => write!(f, "`{package}`'s dependency `{dep}` fits two packages of Cargo.lock"),
            UnitError::Requirement { package, dep, req } => write!(f, "`{package}`'s dependency `{dep}`: requirement `{req}` does not parse"),
            UnitError::Platform { package, platform, error } => write!(f, "`{package}`: platform `cfg({platform})`: {error}"),
            UnitError::RootUnanswered { root } => write!(f, "the root package {} was not answered with its manifest", root.0),
            UnitError::PathOutsideAnchor { package, dep, path } => write!(
                f,
                "`{package}`'s dependency `{dep}` is `path = \"{path}\"`, which leaves the anchor folder blaze reads under, \
                 so no manifest of it was read: start blaze in an enclosing folder and pass this workspace's path or `--manifest-path <workspace>/Cargo.toml`"
            ),
            UnitError::ArtifactDependency { package, dep, kind, artifact } => {
                let table = match kind {
                    DepKind::Normal => "dependencies",
                    DepKind::Dev => "dev-dependencies",
                    DepKind::Build => "build-dependencies",
                };
                f.write_str("package `")?;
                f.write_str(package.as_str())?;
                f.write_str("` depends on `")?;
                f.write_str(dep.as_str())?;
                f.write_str("` via `-Z bindeps` artifact dependency (`[")?;
                f.write_str(table)?;
                f.write_str("]`: ")?;
                if let [only] = artifact.kinds.as_slice() {
                    f.write_str("artifact = \"")?;
                    match only {
                        ArtifactKind::Bin => f.write_str("bin")?,
                        ArtifactKind::BinName(name) => {
                            f.write_str("bin:")?;
                            f.write_str(name.as_str())?;
                        }
                        ArtifactKind::Cdylib => f.write_str("cdylib")?,
                        ArtifactKind::Staticlib => f.write_str("staticlib")?,
                    }
                    f.write_str("\"")?;
                } else {
                    f.write_str("artifact = [")?;
                    for (i, k) in artifact.kinds.iter().enumerate() {
                        if i > 0 {
                            f.write_str(", ")?;
                        }
                        f.write_str("\"")?;
                        match k {
                            ArtifactKind::Bin => f.write_str("bin")?,
                            ArtifactKind::BinName(name) => {
                                f.write_str("bin:")?;
                                f.write_str(name.as_str())?;
                            }
                            ArtifactKind::Cdylib => f.write_str("cdylib")?,
                            ArtifactKind::Staticlib => f.write_str("staticlib")?,
                        }
                        f.write_str("\"")?;
                    }
                    f.write_str("]")?;
                }
                if artifact.lib {
                    f.write_str(", lib = true")?;
                }
                if let Some(target) = &artifact.target {
                    f.write_str(", target = \"")?;
                    f.write_str(target.as_str())?;
                    f.write_str("\"")?;
                }
                f.write_str("), which blaze does not build yet")
            }
        }
    }
}

/// A known bug, planted for the tests' controls (rule 53).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Plant {
    None,
    /// Dev-dependencies count without tests.
    DevLeaks,
    /// Dev-dependencies never count in the feature fixpoint, tests asked or not: a test unit
    /// still links them, with only the features the normal build gave them (the control of
    /// tests/dev_unify.rs).
    DevIgnored,
    /// A feature value naming an optional dependency hidden by `dep:x` turns it on anyway.
    DepMakesImplicit,
    /// `x?/f` turns `x` on.
    WeakEnables,
}
