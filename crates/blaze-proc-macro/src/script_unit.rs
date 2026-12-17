//! A unit graph's build scripts, run for the units they serve: each script's module record
//! found by its package and exact feature set, its environment made from the unit, its outputs
//! from a run in the sandbox ([`ScriptRuntime::run`]; the command's `Script` task record is the
//! only cache of a run, D115).
//!
//! This is the step a driver's build-script task takes, and what feeds the outputs' readers:
//! the world's cfg of a crate (blaze-world's `ScriptOutputs`, by the served unit) and
//! `blaze_build_script::cx::ScriptCx` for `env!("OUT_DIR")` and `include!`.

use std::{
    collections::BTreeMap,
    path::{Path, PathBuf},
    sync::Arc,
};

use blaze_build_script::{
    Env, Outputs, OutputsRef,
    env::{DepMetadata, Given, PackageFacts},
    guarded::GuardedVec,
    key::{CMode, RunLimits},
    probe::Row,
    served::{InPackage, in_package},
    toolchain::Mode,
};
use blaze_own::Alloc;
use blaze_manifest::lock::{Checksum, LockId, LockSource};
use blaze_own::cap::{String as CapString, Vec as CapVec};
use blaze_unit_graph::{CfgAtom, Unit, UnitGraph, UnitId, UnitKind};

use crate::guarded::{Guarded, Scratch, format_into, format_scratch, guard};
use crate::module::{classify_unit_features, sorted_unit_features};

use crate::{
    native_unit::{NativePlacement, NativeSetting, NativeUnitError, native_outputs_in},
    script::{LoadedScript, ScriptError, ScriptRun, ScriptRuntime},
    script_sandbox::{
        Script, ScriptRoot, Tree,
        dep_mount::{DepProducer, DepViewError, DepViews},
        owned_env,
    },
};

/// What every script of one graph shares.
pub struct Setting<'s> {
    /// The store holding `build-script/modules` (the bootstrap's module records).
    pub store: &'s Path,
    pub target: &'s str,
    pub host: &'s str,
    /// The probe table's rows (`probe::pinned_rows`).
    pub table: Arc<Vec<Row>>,
    /// The probe checker and its records when the command's setting turns it on
    /// (script_probes.rs); `None`: the table answers the probes.
    pub probes: Option<crate::script_probes::ScriptProbes>,
    /// The C compiler probe setting (`probe_clang.rs`: `Ready` or deferred `Unavailable`).
    pub c_probes: Option<crate::probe_clang::CProbeSetting>,
    pub c_mode: CMode,
    /// What the command asked for: with each script's closure, where it runs (D69 (3),
    /// [`crate::native_unit::placed`]).
    pub mode: Mode,
    /// The pinned C toolchain and SDK native scripts run with; `None` where the command has
    /// none (a native script is then refused by name, never run as wasm).
    pub native: Option<NativeSetting<'s>>,
    /// What the command's setting says about spawns, chosen once per command
    /// (`crate::fact_pins::command_spawn_setting`): every script of the graph gets it.
    pub spawn_setting: Arc<crate::spawn_route::SpawnSetting>,
    /// For a workspace-member or external path package's build script: the `files <sha256>`
    /// digest of its build-script files (`script_files_digest`), matched in module lookup so
    /// edits invalidate and distinct path packages never collide (rule 21). `None` for
    /// registry/git packages whose sources are already pinned by the lock.
    pub files_digest: Option<&'s str>,
    /// When the build script has transitive `build-dependencies`, the `deps <sha256>` digest
    /// (`script_deps_digest`) covering every dependency's version, features, and source pin
    /// (checksum, git commit, or path files digest) so edits to build-dependencies invalidate
    /// cached modules (rule 21). `None` when the build script has no build-dependencies.
    pub deps_digest: Option<&'s str>,
    /// Canonical 64-hex `ProducerId<Scripts>` digest of the `blaze` compiler for matching
    /// self-compiled native build-script binaries (`builder blaze-native`, Issue #3075, Rule 21).
    /// `Some(hex)` binds native execution to that producer and its exact files and
    /// build-dependency digests. `None` matches only untagged records.
    pub producer: Option<&'s str>,
}

/// A script ready to run: its loaded module, its sandboxed inputs, its environment.
pub struct Prepared<'a> {
    pub loaded: LoadedScript,
    pub script: Arc<Script>,
    pub env: Env<'a>,
}

/// Why a unit's script gave no outputs.
#[derive(Debug)]
pub enum UnitScriptError {
    /// The unit is not a build script.
    NotAScript { unit: UnitId },
    /// No unit names it as its build script.
    ServesNothing { package: String },
    /// No module record of the package with exactly these features.
    NoModule { package: String, features: Vec<String>, store: PathBuf },
    /// The module store could not answer the lookup.
    Lookup(ModuleLookupError),
    /// The module record's bytes could not be read.
    ReadModule { path: PathBuf, error: std::io::Error },
    /// The caller has no files for the package.
    NoFiles { package: String },
    /// The script's own failure: a load, a limit, a refusal, an exit, the records.
    Script(ScriptError),
    /// A direct dependency with `links` gave no outputs, so its metadata (`DEP_<LINKS>_*`)
    /// cannot be given: the script is not run without it.
    Dependency { package: String, dependency: String, links: String },
    /// The scripts' `links` inputs form a cycle through this script.
    LinksCycle { package: String },
    /// A native script's run (D65): its setting, binary, key, record or run.
    Native(NativeUnitError),
    /// A `links` dependency's metadata names a path the script cannot be served (brief S1).
    DepView { package: String, why: DepViewError },
    /// A script placed native (D112) asked to run for a side's cfg (`target`): the native
    /// runner builds for the machine, never for that side (ruling D115 (2), rule 3).
    NativeOnSide { package: String, target: String },
}

impl UnitScriptError {
    /// Whether this failure stems from a missing host tool, fact shim, SDK/shelf, store read
    /// error, or host-environment capability rather than a deterministic crate/script failure
    /// (Issue #3075, Rule 21: never persist as a cached refusal record).
    pub fn is_host_environment_failure(&self) -> bool {
        match self {
            UnitScriptError::Lookup(_) | UnitScriptError::ReadModule { .. } => true,
            UnitScriptError::Native(err) => err.is_host_environment_failure(),
            UnitScriptError::NotAScript { .. }
            | UnitScriptError::ServesNothing { .. }
            | UnitScriptError::NoModule { .. }
            | UnitScriptError::NoFiles { .. }
            | UnitScriptError::Script(_)
            | UnitScriptError::Dependency { .. }
            | UnitScriptError::LinksCycle { .. }
            | UnitScriptError::DepView { .. }
            | UnitScriptError::NativeOnSide { .. } => false,
        }
    }
}

impl core::fmt::Display for UnitScriptError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            UnitScriptError::NotAScript { unit } => write!(f, "unit {} is not a build script", unit.index()),
            UnitScriptError::ServesNothing { package } => write!(f, "the build script of {package} is no unit's build script"),
            UnitScriptError::NoModule { package, features, store } => write!(
                f,
                "no build-script module of {package} with features [{}] in {}/build-script/modules: build it with proc_macro_modules' build-script mode",
                features.join(","),
                store.display()
            ),
            UnitScriptError::Lookup(error) => write!(f, "{error}"),
            UnitScriptError::ReadModule { path, error } => write!(f, "{}: {error}", path.display()),
            UnitScriptError::NoFiles { package } => write!(f, "no files of {package} to run its build script over"),
            UnitScriptError::Script(error) => write!(f, "{error}"),
            UnitScriptError::Dependency { package, dependency, links } => write!(
                f,
                "the build script of {package} needs the metadata of {dependency} (`links = \"{links}\"`, its DEP_* variables), whose build script gave no matching, unique record"
            ),
            UnitScriptError::LinksCycle { package } => write!(f, "the build script of {package} is in a cycle of `links` metadata"),
            UnitScriptError::Native(error) => write!(f, "{error}"),
            UnitScriptError::DepView { package, why } => write!(f, "the build script of {package}: {why}"),
            UnitScriptError::NativeOnSide { package, target } => write!(
                f,
                "the build script of {package} runs native (D112), and a native run builds for the machine, not for `{target}`: it is not run for that side (D115 (2))"
            ),
        }
    }
}

impl core::error::Error for UnitScriptError {}

/// The module record (`<store>/build-script/modules/<key>`) of `name version` compiled with
/// exactly `features`: the one whose identity names all three (and no `files` line, for a
/// lock-pinned package). A native script's record (its identity has a `target` line, D69) is
/// never it: that one holds `script.bin`, not a module. `Ok(None)`: the store holds no such
/// record (no `modules` folder at all included).
pub fn module_of(store: &Path, name: &str, version: &str, features: &[&str]) -> Result<Option<PathBuf>, ModuleLookupError> {
    module_where(store, name, version, features, None, None, None, None)
}

/// [`module_of`] for a package with optional `files <sha256>` identity line (workspace members
/// and external path packages pass `Some(hex)`; lock-pinned packages pass `None`).
pub fn module_of_files(store: &Path, name: &str, version: &str, features: &[&str], files: Option<&str>) -> Result<Option<PathBuf>, ModuleLookupError> {
    module_where(store, name, version, features, None, files, None, None)
}

/// [`module_of_files`] with optional `deps <sha256>` identity line covering the build script's
/// transitive build-dependencies (rule 21).
pub fn module_of_files_and_deps(
    store: &Path,
    name: &str,
    version: &str,
    features: &[&str],
    files: Option<&str>,
    deps: Option<&str>,
) -> Result<Option<PathBuf>, ModuleLookupError> {
    module_where(store, name, version, features, None, files, deps, None)
}

/// The native binary record (`<store>/build-script/modules/<key>`, holding `script.bin`) of
/// `name version` built for `host` with exactly `features` (D69: the interim builder's
/// `native` mode, whose identity adds `target <host>`), scoped by optional canonical
/// `ProducerId<Scripts>` hex (`producer`, Issue #3075, Rule 21).
pub fn module_of_native(
    store: &Path,
    name: &str,
    version: &str,
    features: &[&str],
    host: &str,
    producer: Option<&str>,
) -> Result<Option<PathBuf>, ModuleLookupError> {
    module_where(store, name, version, features, Some(host), None, None, producer)
}

/// [`module_of_native`] with optional `files <sha256>` identity line for path packages and
/// optional canonical `ProducerId<Scripts>` hex (`producer`, Issue #3075, Rule 21).
/// Prefers an exact `files <sha256>` match when present; falls back to an untagged native
/// bootstrap record (`blaze build-script module native 1`, which `placed_in_store` selects via
/// `module_of_native`) when no `files`-tagged native record exists.
pub fn module_of_native_files(
    store: &Path,
    name: &str,
    version: &str,
    features: &[&str],
    host: &str,
    files: Option<&str>,
    producer: Option<&str>,
) -> Result<Option<PathBuf>, ModuleLookupError> {
    if let Some(found) = module_where(store, name, version, features, Some(host), files, None, producer)? {
        return Ok(Some(found));
    }
    if files.is_some() {
        return module_where(store, name, version, features, Some(host), None, None, producer);
    }
    Ok(None)
}

/// The inputs fixed by the native module compiler. Absence of a digest is
/// significant, including for a script that lost its last build dependency.
#[derive(Clone, Copy)]
pub struct NativeInputs<'s> {
    pub files: Option<&'s str>,
    pub build_deps: Option<&'s str>,
    pub producer: &'s str,
}

/// Select by the full native identity before checking for ambiguity. Return
/// the matched text so the binary reader can detect a concurrent replacement.
pub fn module_of_native_inputs(
    store: &Path,
    name: &str,
    version: &str,
    features: &[&str],
    host: &str,
    inputs: NativeInputs<'_>,
) -> Result<Option<(PathBuf, String)>, ModuleLookupError> {
    select_module(store, name, version, features, Some(host), ModuleFilter::Native(inputs))
}

pub(crate) fn module_for_setting(
    setting: &Setting<'_>,
    name: &str,
    version: &str,
    features: &[&str],
) -> Result<Option<PathBuf>, ModuleLookupError> {
    let Some(producer) = setting.producer else {
        return module_of_native_files(setting.store, name, version, features, setting.host, setting.files_digest, None);
    };
    let inputs = NativeInputs { files: setting.files_digest, build_deps: setting.deps_digest, producer };
    let found = module_of_native_inputs(setting.store, name, version, features, setting.host, inputs)?;
    Ok(found.map(|(dir, _)| dir))
}

/// Dependency keys require a digest for every checkout package in the build closure.
#[derive(Debug)]
pub enum DepsDigestError<E = &'static str> {
    Frame(bstd::mem::MemError),
    Path { package: LockId, error: E },
    InvalidPackage(LockId),
}

impl<E: core::fmt::Display> core::fmt::Display for DepsDigestError<E> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Frame(error) => write!(f, "allocating build-script dependency-digest scratch frame: {error:?}"),
            Self::Path { package, error } => write!(f, "reading build dependency {package:?}: {error}"),
            Self::InvalidPackage(package) => write!(f, "build dependency {package:?} is outside the lock"),
        }
    }
}

impl<E: core::fmt::Debug + core::fmt::Display> core::error::Error for DepsDigestError<E> {}

/// Canonical SHA-256 digest of a build-script unit's transitive `UnitKind::Lib | UnitKind::ProcMacro`
/// build-dependencies (resolved against `wasm_graph` when present and uniquely matching the
/// script's exact host-feature side with an exact or WASI-unified superset feature set, so every
/// WASI-added root feature, WASI-side unified dependency feature, and WASI-only direct/transitive
/// build-dep enters the module key without pulling in the package's normal or dev dependencies from
/// `Cargo.lock`, rules 21 & 60).
///
/// When `wasm_graph` is absent (e.g. native build scripts or minimal toolchains without
/// `wasm64-blaze-wasip1`) or does not contain a unique side-and-feature match for `script`, falls
/// back to supplementing host `graph` build-deps with lock-pinned (non-path) `Cargo.lock` metadata
/// so registry/git WASI-only deps still invalidate the digest while unkeyed normal/dev checkout
/// path files are never read into `UnitGraph`'s sealed `CrateList` (Rule 21: prevents `TwoValues`).
/// Returns `Ok(None)` when the build script has no build-dependencies, no WASI-added root features
/// beyond `graph`, and (in fallback mode) no lock dependencies.
pub fn script_deps_digest(
    graph: &UnitGraph<'_>,
    wasm_graph: Option<&UnitGraph<'_>>,
    lock: &blaze_manifest::lock::Lock<'_>,
    script: UnitId,
    mut path_files: impl FnMut(blaze_manifest::lock::LockId) -> Option<String>,
) -> Result<Option<String>, DepsDigestError> {
    let frame = bstd::mem::Frame::new(bstd::mem::Tag::Other).map_err(DepsDigestError::Frame)?;
    Ok(script_deps_digest_with(graph, wasm_graph, lock, script, |id| path_files(id).ok_or("missing required path digest"), &frame)?.map(|s| s.as_str().to_owned()))
}

/// Resolved graph and root unit for walking a build script's dependency closure.
/// Encodes the exact matching outcome so impossible states (such as a host fallback carrying
/// WASI-added root features) cannot be represented.
#[derive(Clone, Copy)]
enum ScriptClosureSource<'g, 'u> {
    HostFallback { graph: &'g UnitGraph<'u>, root: UnitId },
    WasmExact { graph: &'g UnitGraph<'u>, root: UnitId },
    WasmSuperset { graph: &'g UnitGraph<'u>, root: UnitId },
}

impl<'g, 'u> ScriptClosureSource<'g, 'u> {
    fn graph_and_root(self) -> (&'g UnitGraph<'u>, UnitId) {
        match self {
            Self::HostFallback { graph, root } | Self::WasmExact { graph, root } | Self::WasmSuperset { graph, root } => (graph, root),
        }
    }

    fn is_wasm(self) -> bool {
        matches!(self, Self::WasmExact { .. } | Self::WasmSuperset { .. })
    }

    fn has_extra_wasm_root_feats(self) -> bool {
        matches!(self, Self::WasmSuperset { .. })
    }
}

fn push_unit_deps<'g, 'u>(
    active_graph: &'g UnitGraph<'u>,
    u: &Unit<'_>,
    visited: &mut [bool],
    stack: &mut CapVec<(&'g Unit<'u>, &'static str)>,
) using alloc: Alloc<'_> {
    for dep in u.deps.iter() {
        let idx = dep.unit.index();
        if let Some((slot, unit)) = visited.get_mut(idx).filter(|slot| !**slot).zip(active_graph.units.get(idx)) {
            let kind_word = match unit.kind {
                UnitKind::Lib => "lib",
                UnitKind::ProcMacro => "proc-macro",
                UnitKind::Bin(_) | UnitKind::BuildScript | UnitKind::Test { .. }
                | UnitKind::IntegrationTest(_) | UnitKind::Example(_) | UnitKind::Bench(_) => continue,
            };
            *slot = true;
            stack.push((unit, kind_word));
        }
    }
}

fn enqueue_package<E>(id: LockId, seen: &mut [bool], stack: &mut CapVec<LockId>) -> Result<(), DepsDigestError<E>> using alloc: Alloc<'_> {
    let slot = seen.get_mut(id.index()).ok_or(DepsDigestError::InvalidPackage(id))?;
    if !*slot {
        *slot = true;
        stack.push(id);
    }
    Ok(())
}

fn write_path_pin_cached<'a, S: AsRef<str>, E>(
    path_cache: &mut CapVec<Option<Guarded<'a, CapString>>>,
    path_files: &mut impl FnMut(LockId) -> Result<S, E>,
    row: &mut CapString,
    pkg_id: LockId,
) -> Result<(), DepsDigestError<E>> using alloc: Alloc<'a> {
    let slot = path_cache.get_mut(pkg_id.index()).ok_or(DepsDigestError::InvalidPackage(pkg_id))?;
    let hex = match slot {
        Some(hex) => hex,
        None => {
            let pin = path_files(pkg_id).map_err(|error| DepsDigestError::Path { package: pkg_id, error })?;
            slot.insert(guard(CapString::from_str(pin.as_ref()), alloc))
        }
    };
    format_into(row, format_args!("files:{}", hex.0.as_str()));
    Ok(())
}

/// Like [`script_deps_digest`], accepting any `AsRef<str>` return from `path_files` (e.g. `&str`
/// from a caller-side memoization cache) and allocating the returned hex digest in `alloc` so
/// callers avoid global heap allocations on both cache hits and results.
pub fn script_deps_digest_with<S: AsRef<str>, E, A: core::alloc::Allocator>(
    graph: &UnitGraph<'_>,
    wasm_graph: Option<&UnitGraph<'_>>,
    lock: &blaze_manifest::lock::Lock<'_>,
    script: UnitId,
    path_files: impl FnMut(blaze_manifest::lock::LockId) -> Result<S, E>,
    alloc: A,
) -> Result<Option<blaze_own::String<A>>, DepsDigestError<E>> {
    let Some(root) = graph.units.get(script.index()) else { return Ok(None) };
    let frame = bstd::mem::Frame::new(bstd::mem::Tag::Other).map_err(DepsDigestError::Frame)?;
    let scratch = blaze_own::Erased::new(&frame);
    let scratch_alloc = scratch.handle();
    let Some(digest) = (with alloc = scratch_alloc {
        script_deps_digest_inner(graph, root, wasm_graph, lock, script, path_files)
    })? else {
        return Ok(None);
    };
    Ok(Some(blaze_hex::encode_in(&digest, alloc)))
}

fn script_deps_digest_inner<'a, S: AsRef<str>, E>(
    graph: &UnitGraph<'_>,
    root: &Unit<'_>,
    wasm_graph: Option<&UnitGraph<'_>>,
    lock: &blaze_manifest::lock::Lock<'_>,
    script: UnitId,
    mut path_files: impl FnMut(blaze_manifest::lock::LockId) -> Result<S, E>,
) -> Result<Option<[u8; 32]>, DepsDigestError<E>> using alloc: Alloc<'a> {
    let package = |id: LockId| lock.packages.get(id.index()).ok_or(DepsDigestError::<E>::InvalidPackage(id));
    let root_package = package(root.package)?;
    let scratch_alloc = alloc;
    {
        // When the resolved `wasm64-blaze-wasip1` host-unit graph is available and contains a unique
        // side-and-feature match for `script` (preferring an exact feature match, else accepting a
        // unique feature superset when WASI target-gated deps unify extra features onto the script's
        // host-feature side), walk its exact build-dependency closure and fold any WASI-added root
        // features into the digest so every WASI-only dependency and workspace-unified WASI feature
        // enters the module key without touching `Cargo.lock` normal/dev dependencies (rule 21:
        // `UnitGraph`'s key only covers build-deps, rule 60: normal `.rs` edits never invalidate
        // `build.rs` modules). Any missing, ambiguous, or wrong-side match falls back to the host
        // graph + conservative lock walk instead of silently binding to another side's unit.
        let source = match wasm_graph {
            Some(wg) => {
                let want_side = graph.host_unit_side(script);
                let want_feats = sorted_unit_features(root);
                let mut exact_uid: Option<UnitId> = None;
                let mut exact_count: usize = 0;
                let mut superset_uid: Option<UnitId> = None;
                let mut superset_count: usize = 0;
                for (i, u) in wg.units.iter().enumerate() {
                    let uid_raw = u32::try_from(i).map_err(|_| DepsDigestError::Frame(bstd::mem::MemError::TooLarge {
                        tag: bstd::mem::Tag::Other, what: "wasm build-script unit index", wanted: i,
                    }))?;
                    let uid = UnitId(uid_raw);
                    if u.package != root.package
                        || u.kind != UnitKind::BuildScript
                        || wg.host_unit_side(uid) != want_side
                    {
                        continue;
                    }
                    match classify_unit_features(u, want_feats.as_slice()) {
                        crate::module::FeatureMatch::Missing => {}
                        crate::module::FeatureMatch::Exact => {
                            exact_uid.get_or_insert(uid);
                            exact_count += 1;
                        }
                        crate::module::FeatureMatch::Superset => {
                            superset_uid.get_or_insert(uid);
                            superset_count += 1;
                        }
                    }
                }
                if let Some(uid) = exact_uid.filter(|_| exact_count == 1) {
                    ScriptClosureSource::WasmExact { graph: wg, root: uid }
                } else if let Some(uid) = superset_uid.filter(|_| exact_count == 0 && superset_count == 1) {
                    ScriptClosureSource::WasmSuperset { graph: wg, root: uid }
                } else {
                    ScriptClosureSource::HostFallback { graph, root: script }
                }
            }
            None => ScriptClosureSource::HostFallback { graph, root: script },
        };

        let (active_graph, active_root) = source.graph_and_root();
        let active_root_unit = active_graph.units.get(active_root.index());
        if source.is_wasm() && !source.has_extra_wasm_root_feats() && active_root_unit.map_or(true, |u| u.deps.is_empty()) {
            return Ok(None);
        }

        let mut visited = Scratch::with_capacity(active_graph.units.len());
        visited.resize(active_graph.units.len(), false);
        let mut stack = Scratch::new();
        if let Some(slot) = visited.get_mut(active_root.index()) {
            *slot = true;
        }
        if let Some(active_root_unit) = active_root_unit {
            push_unit_deps(active_graph, active_root_unit, &mut visited, &mut stack);
        }

        // Memoize `path_files(pkg_id)` inside this call so each `LockId` is hashed at most once even
        // when multiple units in `active_graph` share a package.
        let mut path_cache: Scratch<'a, Option<Guarded<'a, CapString>>> =
            Scratch::with_capacity(lock.packages.len());
        for _ in 0..lock.packages.len() {
            path_cache.push(None);
        }

        let mut lock_seen = Scratch::with_capacity(if source.is_wasm() { 0 } else { lock.packages.len() });
        let mut lock_stack = Scratch::new();
        if !source.is_wasm() {
            lock_seen.resize(lock.packages.len(), false);
            // Without a unique `wasm_graph` match, seed the lock walk from `root.package` so WASI-only
            // registry/git build-deps (absent from the host `UnitGraph`) still enter the digest.
            // Path packages NOT in `active_graph` are NEVER hashed via `path_files` here because
            // `Cargo.lock` mixes normal/dev/build deps and `UnitGraph`'s key only sweeps build-deps
            // (rule 21).
            *lock_seen.get_mut(root.package.index()).ok_or(DepsDigestError::InvalidPackage(root.package))? = true;
            for &child in root_package.deps.iter() {
                enqueue_package(child, &mut lock_seen, &mut lock_stack)?;
            }
        }

        let mut lines = Scratch::new();
        if let Some(active_root_unit) = active_root_unit.filter(|_| source.has_extra_wasm_root_feats()) {
            let root_feats = sorted_unit_features(active_root_unit);
            let mut row = guard(CapString::from_str("root-wasm-features "), scratch_alloc);
            for (i, f) in root_feats.iter().enumerate() {
                if i > 0 {
                    row.0.push(',');
                }
                row.0.push_str(f);
            }
            lines.push(row);
        }
        while let Some((u, kind_word)) = stack.pop() {
            let pkg = package(u.package)?;
            push_unit_deps(active_graph, u, &mut visited, &mut stack);
            if let Some(dep_bs) = u.build_script {
                if let Some(slot) = visited.get_mut(dep_bs.index()).filter(|slot| !**slot) {
                    *slot = true;
                    if let Some(bs_unit) = active_graph.units.get(dep_bs.index()) {
                        push_unit_deps(active_graph, bs_unit, &mut visited, &mut stack);
                    }
                }
            }
            if !source.is_wasm() {
                enqueue_package(u.package, &mut lock_seen, &mut lock_stack)?;
            }
            let feats = sorted_unit_features(u);
            let mut row = format_scratch(scratch_alloc, format_args!("{} {} {} ", u.name.as_str(), u.version.as_str(), kind_word));
            for (i, f) in feats.iter().enumerate() {
                if i > 0 {
                    row.0.push(',');
                }
                row.0.push_str(f);
            }
            row.0.push(' ');
            match (&pkg.checksum, &pkg.source) {
                (Checksum::Sha256(sum), LockSource::Path | LockSource::Git { .. } | LockSource::Registry { .. }) => {
                    format_into(&mut row.0, format_args!("checksum:{} {}", sum.as_str(), pkg.source_text.as_str()));
                }
                (Checksum::Absent, LockSource::Path) => write_path_pin_cached(&mut path_cache, &mut path_files, &mut row.0, u.package)?,
                (Checksum::Absent, LockSource::Git { commit, .. }) => {
                    format_into(&mut row.0, format_args!("git:{} {}", commit.as_str(), pkg.source_text.as_str()));
                }
                (Checksum::Absent, LockSource::Registry { .. }) => {
                    format_into(&mut row.0, format_args!("source:{}", pkg.source_text.as_str()));
                }
            }
            lines.push(row);
        }

        let mut lock_lines = Scratch::new();
        while let Some(pkg_id) = lock_stack.pop() {
            let pkg = package(pkg_id)?;
            for &child in pkg.deps.iter() {
                enqueue_package(child, &mut lock_seen, &mut lock_stack)?;
            }
            let mut row = format_scratch(scratch_alloc, format_args!("lock {} {} ", pkg.name.as_str(), pkg.version));
            match (&pkg.checksum, &pkg.source) {
                (Checksum::Sha256(sum), LockSource::Path | LockSource::Git { .. } | LockSource::Registry { .. }) => {
                    format_into(&mut row.0, format_args!("checksum:{}", sum.as_str()));
                }
                // When `wasm_graph` was supplied for a wasm script but lacked an exact side-and-feature
                // match, pin lock-reachable path dependencies by their actual file contents so WASI-only
                // path build-dependencies absent from the host graph still invalidate the digest
                // (rule 21). When `wasm_graph` is `None` (native build scripts or minimal toolchains),
                // never read checkout files for lock-only path entries outside `active_graph` because
                // `Cargo.lock` mixes normal/dev deps not in `UnitGraph`'s key (prevents `TwoValues`).
                (Checksum::Absent, LockSource::Path) => {
                    if wasm_graph.is_some() {
                        write_path_pin_cached(&mut path_cache, &mut path_files, &mut row.0, pkg_id)?;
                    } else {
                        row.0.push_str("path:lock");
                    }
                }
                (Checksum::Absent, LockSource::Git { commit, .. }) => {
                    format_into(&mut row.0, format_args!("git:{}", commit.as_str()));
                }
                (Checksum::Absent, LockSource::Registry { .. }) => {
                    format_into(&mut row.0, format_args!("source:{}", pkg.source_text.as_str()));
                }
            }
            lock_lines.push(row);
        }
        if lines.is_empty() && lock_lines.is_empty() {
            return Ok(None);
        }
        let mut joined = guard(CapString::new(), scratch_alloc);
        for rows in [&mut lines, &mut lock_lines] {
            rows.sort_unstable_by(|a, b| a.0.as_str().cmp(b.0.as_str()));
            let mut previous = None;
            for row in rows.iter() {
                let text = row.0.as_str();
                if previous == Some(text) {
                    continue;
                }
                if !joined.0.is_empty() {
                    joined.0.push('\n');
                }
                joined.0.push_str(text);
                previous = Some(text);
            }
        }
        Ok(Some(blaze_sha256::digest(joined.0.as_bytes())))
    }
}

/// Split after an opening delimiter. Literals are single tokens, so delimiters
/// inside a quoted path or macro argument never affect the depth.
fn script_group<'a, 's>(tokens: &'a [&'s str]) -> (&'a [&'s str], &'a [&'s str]) {
    let mut depth = 0usize;
    for (i, token) in tokens.iter().enumerate() {
        match *token {
            "(" | "[" | "{" => depth += 1,
            ")" | "]" | "}" if depth == 0 => {
                if let Some(group) = tokens.get(..i).zip(tokens.get(i + 1..)) {
                    return group;
                }
                break;
            }
            ")" | "]" | "}" => depth -= 1,
            _ => {}
        }
    }
    (tokens, &[])
}

/// Consume a single static include argument. Keep the manifest anchor symbolic so
/// the checkout's absolute path never enters the key. Unknown expressions must
/// fail the walk instead of silently dropping an input.
fn include_argument<'a, 's>(
    tokens: &'a [&'s str],
    path: &mut String,
    manifest: &mut bool,
    depth: usize,
) -> Option<&'a [&'s str]> {
    if depth == 32 {
        return None;
    }
    let (first, rest) = tokens.split_first()?;
    if first.contains('"') {
        return blaze_expand::decode_str_literal(first, |ch| path.push(ch)).then_some(rest);
    }
    let tokens = tokens.strip_prefix(&[":", ":"]).unwrap_or(tokens);
    let tokens = match tokens {
        ["core" | "std", ":", ":", rest @ ..] => rest,
        _ => tokens,
    };
    let [name, "!", "(" | "[" | "{", more @ ..] = tokens else { return None };
    let (mut args, tail) = script_group(more);
    match name.strip_prefix("r#").unwrap_or(*name) {
        "env" if !*manifest && path.is_empty() => {
            let [literal] = args.strip_suffix(&[","]).unwrap_or(args) else { return None };
            let mut key = String::new();
            if !blaze_expand::decode_str_literal(literal, |ch| key.push(ch)) || key != "CARGO_MANIFEST_DIR" {
                return None;
            }
            *manifest = true;
        }
        "concat" => {
            while !args.is_empty() {
                args = include_argument(args, path, manifest, depth + 1)?;
                if !args.is_empty() {
                    args = args.strip_prefix(&[","])?;
                }
            }
        }
        _ => return None,
    }
    Some(tail)
}

enum ScriptInput {
    Module { explicit: bool },
    IncludeSource,
    IncludeData,
}

/// The bridge scanner keeps literals atomic and drops comments. Walk only declarations,
/// retaining a path attribute across other attributes and restricted visibility.
fn script_modules(
    file: &Path,
    explicit_path_anchor: bool,
    text: &str,
    mut visit: impl FnMut(&Path, ScriptInput) -> std::io::Result<()>,
) -> std::io::Result<()> {
    let invalid = || std::io::Error::new(std::io::ErrorKind::InvalidData, format!("invalid script path: {}", file.display()));
    let parent = file.parent().ok_or_else(invalid)?;
    let stem = file.file_stem().ok_or_else(invalid)?;
    let module_dir = if explicit_path_anchor || stem == "mod" { parent.to_owned() } else { parent.join(stem) };
    // Dense punctuation expands to one fat pointer per byte. Limit the token
    // table itself, independently of the bytes read from the file.
    const MAX_TOKENS: usize = (64 << 20) / core::mem::size_of::<&str>();
    let mut scanner = crate::server::source_tokens(text);
    let frame = blaze_mem::Frame::new(blaze_mem::Tag::Other)
        .map_err(|error| std::io::Error::new(std::io::ErrorKind::OutOfMemory, format!("script module scan: {error}")))?;
    let scratch = blaze_own::Erased::new(&frame);
    let alloc = scratch.handle();
    let mut tokens = GuardedVec::new_in(alloc);
    tokens.extend_from_iter(scanner.by_ref().take(MAX_TOKENS));
    if scanner.next().is_some() {
        return Err(std::io::Error::new(std::io::ErrorKind::InvalidData, format!("too many script tokens in {}", file.display())));
    }
    let mut rest = tokens.as_slice();
    // Includes can occur inside other macro arguments (e.g. println!).
    // Scan them once, independently of the declaration walk below.
    while !rest.is_empty() {
        match rest {
            ["stringify" | "r#stringify", "!", "(" | "[" | "{", more @ ..] => rest = script_group(more).1,
            [kind, "!", "(" | "[" | "{", more @ ..]
                if matches!(kind.strip_prefix("r#").unwrap_or(*kind), "include" | "include_str" | "include_bytes") =>
            {
                let (args, tail) = script_group(more);
                let args = args.strip_suffix(&[","]).unwrap_or(args);
                let unresolved = || std::io::Error::new(
                    std::io::ErrorKind::InvalidData,
                    format!("cannot resolve {kind}! path in {}", file.display()),
                );
                let mut decoded = String::new();
                let mut manifest = false;
                let remaining = include_argument(args, &mut decoded, &mut manifest, 0).ok_or_else(unresolved)?;
                if !remaining.is_empty() || decoded.is_empty() || decoded.contains(['\0', '\\', ':']) {
                    return Err(unresolved());
                }
                let (folder, written) = if manifest {
                    ("", decoded.strip_prefix('/').ok_or_else(unresolved)?)
                } else {
                    (parent.to_str().ok_or_else(unresolved)?, decoded.as_str())
                };
                // Expansion resolves '..' lexically, even when a cancelled
                // directory does not exist or is a symlink.
                let root = blaze_expand::ReadRoot { origin: blaze_expand::SourceOrigin::Package, package: "" };
                let parts = blaze_expand::include_target(root, folder, written, alloc).map_err(|error| {
                    std::io::Error::new(std::io::ErrorKind::PermissionDenied, format!("{}: {decoded}: {error}", file.display()))
                })?;
                let path = parts.iter().copied().collect::<PathBuf>();
                if path.as_os_str().is_empty() {
                    return Err(unresolved());
                }
                // Only include! can introduce more declarations. A data file
                // can contain arbitrary bytes, including invalid UTF-8.
                let input = if matches!(*kind, "include" | "r#include") {
                    ScriptInput::IncludeSource
                } else {
                    ScriptInput::IncludeData
                };
                visit(&path, input)?;
                rest = tail;
            }
            [_, tail @ ..] => rest = tail,
            [] => break,
        }
    }
    rest = tokens.as_slice();
    let mut paths = GuardedVec::new_in(alloc);
    let mut use_default = true;
    let mut dirs = GuardedVec::new_in(alloc);
    dirs.push(module_dir);
    let mut in_inline = false;
    let mut scopes = GuardedVec::new_in(alloc);
    // Outer inline scopes retain all their directories. A per-level cap alone
    // permits quadratic growth with deeply nested declarations.
    let mut path_bytes = 64usize << 20;
    let mut child_dir = |base: &Path, name: &str| -> std::io::Result<PathBuf> {
        let bytes = base.as_os_str().len().saturating_add(name.len()).saturating_add(1);
        path_bytes = path_bytes.checked_sub(bytes).ok_or_else(|| {
            std::io::Error::new(std::io::ErrorKind::InvalidData, format!("too many inline module path bytes in {}", file.display()))
        })?;
        Ok(base.join(name))
    };
    while !rest.is_empty() {
        match rest {
            [ident, "!", "(" | "[" | "{", more @ ..]
                if ident.starts_with('_') || ident.starts_with(char::is_alphabetic) =>
            {
                paths.clear();
                use_default = true;
                rest = script_group(more).1;
            }
            ["#", "[", more @ ..] => {
                let (attr, tail) = script_group(more);
                rest = tail;
                if let ["path", "=", literal] = attr {
                    paths.push(*literal);
                    use_default = false;
                } else if let ["cfg_attr", "(", args @ .., ")"] = attr {
                    // Only attributes after the predicate can set a path. Enter nested
                    // cfg_attr lists, skipping predicates and unrelated attribute groups.
                    let mut args = args;
                    while !args.is_empty() {
                        args = match args {
                            [",", "path", "=", literal, tail @ ..] => {
                                paths.push(*literal);
                                tail
                            }
                            [",", "cfg_attr", "(", tail @ ..] => tail,
                            ["(" | "[" | "{", tail @ ..] => script_group(tail).1,
                            [_, tail @ ..] => tail,
                            [] => break,
                        };
                    }
                }
            }
            ["pub", "(", more @ ..] => {
                let Some(end) = more.iter().position(|&t| t == ")") else { break };
                rest = more.get(end + 1..).ok_or_else(invalid)?;
            }
            ["pub", more @ ..] => rest = more,
            ["mod", name, delimiter @ (";" | "{"), more @ ..] => {
                let name = name.strip_prefix("r#").unwrap_or(*name);
                // A chain of cfg_attr(path) can double the candidate set
                // at every level. Refuse an unbounded cross product.
                if dirs.len().saturating_mul(paths.len() + usize::from(use_default)) > 4096 {
                    return Err(std::io::Error::new(std::io::ErrorKind::InvalidData,
                        format!("too many conditional module paths in {}", file.display())));
                }
                let mut children = GuardedVec::new_in(alloc);
                for &literal in &paths {
                    let mut decoded = String::new();
                    if !blaze_expand::decode_str_literal(literal, |ch| decoded.push(ch)) {
                        return Err(std::io::Error::new(std::io::ErrorKind::InvalidData, format!("invalid #[path] in {}", file.display())));
                    }
                    for dir in &dirs {
                        let base = if in_inline { dir.as_path() } else { parent };
                        if *delimiter == "{" {
                            children.push(child_dir(base, &decoded)?);
                        } else {
                            visit(&base.join(&decoded), ScriptInput::Module { explicit: true })?;
                        }
                    }
                }
                paths.clear();
                if use_default {
                    for dir in &dirs {
                        if *delimiter == "{" {
                            children.push(child_dir(dir, name)?);
                        } else {
                            let sibling = (!in_inline && dir != parent).then_some(parent);
                            for base in std::iter::once(dir.as_path()).chain(sibling) {
                                let child = base.join(name);
                                for ext in ["rs", "bl"] {
                                    visit(&child.with_extension(ext), ScriptInput::Module { explicit: false })?;
                                    visit(&child.join("mod").with_extension(ext), ScriptInput::Module { explicit: false })?;
                                }
                            }
                        }
                    }
                }
                if *delimiter == "{" {
                    scopes.push(Some((std::mem::replace(&mut dirs, children), in_inline)));
                    in_inline = true;
                }
                use_default = true;
                rest = more;
            }
            [token, tail @ ..] => {
                paths.clear();
                use_default = true;
                if *token == "{" {
                    scopes.push(None);
                } else if *token == "}" {
                    if let Some(Some((outer, was_inline))) = scopes.pop() {
                        dirs = outer;
                        in_inline = was_inline;
                    }
                }
                rest = tail;
            }
            [] => break,
        }
    }
    Ok(())
}

/// Resolve only package-local module files. Missing candidates are normal for alternative
/// spellings and cfg-disabled modules. Check both lexical traversal and symlink targets.
fn script_module_file(pkg: &Path, rel: &Path) -> std::io::Result<Option<(String, PathBuf)>> {
    use std::io::{Error, ErrorKind};
    use std::path::Component;

    let escape = || Error::new(ErrorKind::PermissionDenied, format!("script module escapes package: {}", rel.display()));
    let mut normalized = PathBuf::new();
    for part in rel.components() {
        match part {
            Component::Normal(name) => normalized.push(name),
            Component::CurDir => {}
            Component::ParentDir if normalized.pop() => {}
            Component::ParentDir | Component::RootDir | Component::Prefix(_) => return Err(escape()),
        }
    }
    let full = match pkg.join(rel).canonicalize() {
        Ok(full) => full,
        Err(e) if matches!(e.kind(), ErrorKind::NotFound | ErrorKind::NotADirectory) => return Ok(None),
        Err(e) => return Err(e),
    };
    full.strip_prefix(pkg).map_err(|_| escape())?;
    if !full.metadata()?.is_file() {
        return Ok(None);
    }
    // A symlink followed by ".." can change the meaning of lexical normalization.
    // Never reopen a normalized name that resolves to a different file.
    if normalized != rel && pkg.join(&normalized).canonicalize()? != full {
        return Err(escape());
    }
    let name = normalized.to_str().ok_or_else(|| Error::new(ErrorKind::InvalidData, format!("non-UTF-8 script path: {}", rel.display())))?;
    Ok(Some((name.replace(std::path::MAIN_SEPARATOR, "/"), full)))
}

/// Hash the manifest, top-level sources, dedicated script directory and the transitive
/// module files of the script. Ordinary library and test edits stay out of the key unless
/// the script names those files.
pub fn script_files_digest(pkg_dir: &Path, script_root: &str) -> Result<String, std::io::Error> {
    digest_script(pkg_dir, script_root, None)
}

/// Return the legacy files pin and the static include candidates from the same walk.
/// This can overapproximate cfg-disabled branches. Record actual compiler reads too
/// for paths introduced by expansion and for other crates in the closure.
pub fn script_files_digest_with_reads(
    pkg_dir: &Path,
    script_root: &str,
) -> std::io::Result<(String, crate::include_reads::ReadSet)> {
    let mut reads = crate::include_reads::ReadSet::default();
    let digest = digest_script(pkg_dir, script_root, Some(&mut reads))?;
    Ok((digest, reads))
}

fn digest_script(
    pkg_dir: &Path,
    script_root: &str,
    mut reads: Option<&mut crate::include_reads::ReadSet>,
) -> std::io::Result<String> {
    use crate::include_reads::{Scope, open_relative, open_root, read_bytes};
    use std::io::{Error, ErrorKind};
    let mut includes = std::collections::BTreeSet::new();
    let package = pkg_dir.canonicalize()?;
    let package_dir = open_root(&package)?;
    // Keep local module aliases, but walk the resolved target from a pinned
    // directory. Reopening the absolute path could follow a substituted link.
    // Bound all materialized files, including aliases, before read_bytes grows
    // its buffer. Scanned sources stay resident until the sorted hash pass.
    let mut bytes_left = RunLimits::STANDARD.memory;
    let mut read_input = |full: &Path| -> std::io::Result<Vec<u8>> {
        let relative = full.strip_prefix(&package).map_err(|_| {
            Error::new(ErrorKind::PermissionDenied, format!("script input outside package: {}", full.display()))
        })?;
        let name = relative.to_str().ok_or_else(|| Error::new(ErrorKind::InvalidData, "non-UTF-8 script target"))?;
        let file = open_relative(&package_dir, &name.replace(std::path::MAIN_SEPARATOR, "/"))?.ok_or_else(|| {
            Error::new(ErrorKind::NotFound, format!("missing script input: {name}"))
        })?;
        let before = file.metadata()?;
        bytes_left = bytes_left.checked_sub(before.len()).ok_or_else(|| {
            Error::new(ErrorKind::InvalidData, format!("script input byte limit exceeded at {name}"))
        })?;
        read_bytes(file, &before)
    };
    let (root, canonical) = script_module_file(&package, Path::new(script_root))?.ok_or_else(|| {
        std::io::Error::new(std::io::ErrorKind::NotFound, format!("missing script root: {}", package.join(script_root).display()))
    })?;
    // Charge directory entries and probes before queueing them. Repeated
    // declarations can enqueue the same file many times before it is popped.
    let mut steps_left = 1_048_576usize;
    let mut step = || -> std::io::Result<()> {
        steps_left = steps_left.checked_sub(1).ok_or_else(|| {
            Error::new(ErrorKind::InvalidData, format!("script file walk limit exceeded for {script_root}"))
        })?;
        Ok(())
    };
    let mut seen = std::collections::BTreeMap::<String, Option<String>>::new();
    let mut add_path = |rel: &str| {
        let norm = rel.trim_start_matches("./");
        if !norm.is_empty() {
            seen.insert(norm.to_owned(), None);
        }
    };
    add_path("Cargo.toml");
    add_path(&root);
    for entry in std::fs::read_dir(pkg_dir)? {
        let entry = entry?;
        step()?;
        let name = entry.file_name();
        let Some(s) = name.to_str() else { continue };
        if (s.ends_with(".rs") || s.ends_with(".bl")) && entry.file_type()?.is_file() {
            add_path(s);
        }
    }
    if let Some((parent, _)) = root.rsplit_once('/').filter(|&(parent, _)| {
        !matches!(parent.split('/').next(), Some("src" | "tests" | "benches" | "examples"))
    }) {
        let mut stack = vec![parent.to_owned()];
        while let Some(dir_rel) = stack.pop() {
            let full_dir = pkg_dir.join(&dir_rel);
            for entry in std::fs::read_dir(&full_dir)? {
                let entry = entry?;
                step()?;
                let Some(name) = entry.file_name().to_str().map(str::to_owned) else { continue };
                let ft = entry.file_type()?;
                if !in_package(name.as_bytes(), ft.is_dir(), InPackage::Beneath) {
                    continue;
                }
                let child = format!("{dir_rel}/{name}");
                if ft.is_dir() {
                    stack.push(child);
                } else if ft.is_file() && (name.ends_with(".rs") || name.ends_with(".bl")) {
                    add_path(&child);
                }
            }
        }
    }
    // Only ancestors form cycles. Two aliases of one file can have different
    // child directories, as can default and explicit paths to the same file.
    enum Pending {
        Enter { rel: String, canonical: PathBuf, explicit_path_anchor: Option<bool> },
        Leave(PathBuf),
    }
    let mut visited_canonical = std::collections::BTreeSet::new();
    let mut scanned = std::collections::BTreeSet::new();
    let mut checked = std::collections::BTreeSet::new();
    let mut pending = vec![Pending::Enter { rel: root, canonical, explicit_path_anchor: Some(true) }];
    while let Some(next) = pending.pop() {
        match next {
            Pending::Leave(canonical) => {
                visited_canonical.remove(&canonical);
            }
            Pending::Enter { rel, canonical, explicit_path_anchor } => {
                // Preserve link spelling even for identical targets. Trailing slashes
                // distinguish these sorted records from ordinary source files.
                for part in Path::new(&rel).ancestors() {
                    if part.as_os_str().is_empty() || !checked.insert(part.to_owned()) {
                        break;
                    }
                    let path = package.join(part);
                    if path.symlink_metadata()?.is_symlink() {
                        let target = std::fs::read_link(&path)?;
                        let local = target.strip_prefix(&package).or_else(|_| target.strip_prefix(pkg_dir)).unwrap_or(&target);
                        let text = local.to_str().ok_or_else(|| {
                            std::io::Error::new(std::io::ErrorKind::InvalidData, format!("non-UTF-8 link target: {}", path.display()))
                        })?;
                        seen.insert(format!("{}/", part.display()), Some(text.replace(std::path::MAIN_SEPARATOR, "/")));
                    }
                }
                let source = seen.entry(rel.clone()).or_default();
                let Some(explicit_path_anchor) = explicit_path_anchor else { continue };
                if !visited_canonical.contains(&canonical) && scanned.insert((rel.clone(), explicit_path_anchor)) {
                    visited_canonical.insert(canonical.clone());
                    let text = match source {
                        Some(text) => text,
                        None => source.insert(String::from_utf8(read_input(&canonical)?).map_err(|error| {
                            Error::new(ErrorKind::InvalidData, format!("invalid UTF-8 in {rel}: {error}"))
                        })?),
                    };
                    pending.push(Pending::Leave(canonical));
                    script_modules(Path::new(&rel), explicit_path_anchor, text, |candidate, input| {
                        step()?;
                        let resolved = script_module_file(&package, candidate)?;
                        let explicit_path_anchor = match input {
                            ScriptInput::Module { explicit } => Some(explicit),
                            ScriptInput::IncludeSource | ScriptInput::IncludeData => {
                                if let Some((name, _)) = &resolved {
                                    if reads.is_some() {
                                        // A local sidecar verifies the logical spelling, so
                                        // it cannot accept a link to a regular target.
                                        if open_relative(&package_dir, name)?.is_none() {
                                            return Err(Error::new(ErrorKind::NotFound, format!("include disappeared during walk: {name}")));
                                        }
                                        includes.insert(name.clone());
                                    }
                                } else {
                                    let path = candidate.to_str().ok_or_else(|| {
                                        Error::new(ErrorKind::InvalidData, "non-UTF-8 include candidate")
                                    })?;
                                    let path = path.replace(std::path::MAIN_SEPARATOR, "/");
                                    // Module probing treats directories and non-directory
                                    // ancestors like missing alternatives. An include must
                                    // establish actual absence under the sidecar's rules.
                                    if open_relative(&package_dir, &path)?.is_some() {
                                        return Err(Error::new(ErrorKind::InvalidData, format!("include appeared during walk: {path}")));
                                    }
                                    if let Some(set) = reads.as_deref_mut() {
                                        set.record(Scope::Package, &path, None)?;
                                    }
                                }
                                matches!(input, ScriptInput::IncludeSource).then_some(true)
                            }
                        };
                        if let Some((rel, canonical)) = resolved {
                            pending.push(Pending::Enter { rel, canonical, explicit_path_anchor });
                        }
                        Ok(())
                    })?;
                }
            }
        }
    }
    // Keep the wire order independent of discovery order.
    let mut hasher = crate::module::FilesHasher::new();
    for (norm, source) in seen {
        let bytes = match source {
            Some(text) => text.into_bytes(),
            None => {
                let (_, full) = script_module_file(&package, Path::new(&norm))?.ok_or_else(|| {
                    std::io::Error::new(std::io::ErrorKind::NotFound, format!("missing script input: {norm}"))
                })?;
                read_input(&full)?
            }
        };
        if let Some(set) = reads.as_deref_mut() {
            if includes.contains(&norm) {
                set.record(Scope::Package, &norm, Some(&bytes))?;
            }
        }
        hasher.update_file(norm.as_str(), bytes.as_slice());
    }
    Ok(blaze_hex::Hex(&hasher.finish()).to_string())
}

/// Why the module store could not answer a lookup: each names the path (rule 19), and none is
/// taken as "no record" (rule 3).
#[derive(Debug)]
pub enum ModuleLookupError {
    /// The store's `build-script/modules` folder could not be listed (other than absent).
    List { folder: PathBuf, error: std::io::Error },
    /// A record's identity or its optional compile-time inputs could not be verified.
    Identity { path: PathBuf, error: std::io::Error },
    /// Two records answer one ask (a toolchain or closure each, same name, version, features
    /// and runner): which is meant is not decided by the store's listing order (rules 21, 25).
    Ambiguous { first: PathBuf, second: PathBuf },
}

impl core::fmt::Display for ModuleLookupError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            ModuleLookupError::List { folder, error } => write!(f, "{}: the module store could not be listed: {error}", folder.display()),
            ModuleLookupError::Identity { path, error } => write!(f, "{}: a module record's identity could not be read: {error}", path.display()),
            ModuleLookupError::Ambiguous { first, second } => write!(
                f,
                "{} and {}: two module records answer one ask (name, version, features, runner); remove the stale one",
                first.display(),
                second.display()
            ),
        }
    }
}

impl core::error::Error for ModuleLookupError {}

/// Each record of the store as (its folder, its identity's text), sorted by folder; none when
/// the store has no `modules` folder.
///
/// A listing and one read a record: the interim builder names a record by the SHA-256 of its
/// whole identity (scripts proc_macro_modules build_scripts.rs: origin, the lock's closure,
/// toolchain, shim), which an ask (name, version, features, runner) cannot compute, so the
/// folder cannot be joined from the ask until the builder also writes an ask-named pointer.
fn records(store: &Path) -> Result<Vec<(PathBuf, String)>, ModuleLookupError> {
    let folder = store.join("build-script/modules");
    let entries = match std::fs::read_dir(&folder) {
        Ok(entries) => entries,
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(Vec::new()),
        Err(error) => return Err(ModuleLookupError::List { folder, error }),
    };
    let mut found = Vec::new();
    let mut bytes_left = RunLimits::STANDARD.memory;
    for entry in entries {
        let entry = entry.map_err(|error| ModuleLookupError::List { folder: folder.clone(), error })?;
        // Skip dot-prefixed entries (staging directories like `.tmp.*` or OS metadata like `.DS_Store`)
        // and non-directory files so concurrent publishers never race with a store scan.
        if entry.file_name().to_str().map_or(false, |n| n.starts_with('.')) {
            continue;
        }
        if !entry.file_type().map_err(|error| ModuleLookupError::List { folder: folder.clone(), error })?.is_dir() {
            continue;
        }
        let path = entry.path().join("identity");
        let identity = (|| {
            use crate::include_reads::{open_artifact, read_bytes};
            use std::io::{Error, ErrorKind};
            let (file, meta) = open_artifact(&path)?;
            // Bound the identity like its include manifest, before reading any payload.
            if meta.len() > 16 << 20 {
                return Err(Error::new(ErrorKind::InvalidData, "build-script identity exceeds 16 MiB"));
            }
            bytes_left = bytes_left.checked_sub(meta.len()).ok_or_else(|| {
                Error::new(ErrorKind::InvalidData, "build-script identity listing exceeds memory limit")
            })?;
            String::from_utf8(read_bytes(file, &meta)?).map_err(|error| Error::new(ErrorKind::InvalidData, error))
        })().map_err(|error| ModuleLookupError::Identity { path, error })?;
        found.push((entry.path(), identity));
    }
    found.sort_unstable_by(|a, b| a.0.cmp(&b.0));
    Ok(found)
}

/// Every record of the store whose identity names `name` and `version`, whatever its features
/// and runner: (its folder, its identity's text), sorted by folder. What a refusal of a lookup
/// shows beside the asked identity (rule 19): which line of the nearest record differs.
pub fn records_named(store: &Path, name: &str, version: &str) -> Result<Vec<(PathBuf, String)>, ModuleLookupError> {
    let (name, version) = (format!("name {name}"), format!("version {version}"));
    let mut found = records(store)?;
    found.retain(|(_, identity)| identity.lines().any(|l| l == name) && identity.lines().any(|l| l == version));
    Ok(found)
}

/// Current native host build-script module identity header (`blaze build-script module 3`): kept
/// at v3 so existing Tier-2 native host records remain usable without re-bootstrapping while
/// still selecting one version cleanly (no `Ambiguous` collisions).
pub const NATIVE_MODULE_HEADER: &str = "blaze build-script module 3";

/// Native host build-script module identity header written by the native module compiler
/// (`blaze build-script module native 1`, D69). Accepted by native lookups alongside
/// [`NATIVE_MODULE_HEADER`] so pre-built Tier-2 native host binaries (`reth-mdbx-sys`,
/// `sha3-asm`, `libproc`, `librocksdb-sys`, etc.) resolve cleanly without re-bootstrapping.
pub const NATIVE_BOOTSTRAP_HEADER: &str = "blaze build-script module native 1";

/// Identity line written by Blaze's native self-compiler (`native_module_compile.rs`) to mark
/// self-compiled host build-script binaries (`script.bin`).
pub const NATIVE_SELF_LINE: &str = "builder blaze-native";

/// Identity line prefix committing a self-compiled native build-script module to the canonical
/// `ProducerId<Scripts>` hex digest (Issue #3075, Rule 21).
pub const PRODUCED_ID_PREFIX: &str = "producer ";

/// The record whose header matches [`NATIVE_MODULE_HEADER`] or [`NATIVE_BOOTSTRAP_HEADER`]
/// (for `host: Some`) or [`NATIVE_BOOTSTRAP_HEADER`] (for `host: None`), and whose identity names
/// `name`, `version`, `features` and, for `host`, `target <host>`; for `None`, one with no
/// `target` line.
///
/// Producer scoping (`producer`, Issue #3075, Rule 21):
/// - When `producer: Some(want)` is given:
///   - A record carrying `producer <got>` matches iff `got == want` (so upgraded `blaze` binaries
///     never reuse older self-compiled modules and never collide with `Ambiguous`).
///   - A stale pre-fix `builder blaze-native` record lacking a `producer ` line is rejected.
///   - Untagged bootstrap/test fixtures (no `producer ` line and not `builder blaze-native`) stay
///     accepted when no exact `producer <want>` record exists.
/// - When `producer: None` is given: only untagged records (no `producer ` line) match.
///
/// Two matching records in the selected tier are a typed refusal (`Ambiguous`), never the first in
/// the listing's order.
fn module_where(
    store: &Path,
    name: &str,
    version: &str,
    features: &[&str],
    host: Option<&str>,
    files: Option<&str>,
    deps: Option<&str>,
    producer: Option<&str>,
) -> Result<Option<PathBuf>, ModuleLookupError> {
    let filter = ModuleFilter::Index { files, deps, producer };
    Ok(select_module(store, name, version, features, host, filter)?.map(|(dir, _)| dir))
}

#[derive(Clone, Copy)]
enum ModuleFilter<'s> {
    Index { files: Option<&'s str>, deps: Option<&'s str>, producer: Option<&'s str> },
    Native(NativeInputs<'s>),
}

fn select_module(
    store: &Path,
    name: &str,
    version: &str,
    features: &[&str],
    host: Option<&str>,
    filter: ModuleFilter<'_>,
) -> Result<Option<(PathBuf, String)>, ModuleLookupError> {
    let (files, deps, producer) = match filter {
        ModuleFilter::Index { files, deps, producer } => (files, deps, producer),
        ModuleFilter::Native(inputs) => (inputs.files, None, Some(inputs.producer)),
    };
    let mut sorted = features.to_vec();
    sorted.sort_unstable();
    let lines = [format!("name {name}"), format!("version {version}"), format!("features {}", sorted.join(","))];

    let scratch = blaze_own::Erased::new(sorted.allocator());
    let mut exact_matches = GuardedVec::new_in(scratch.handle());
    let mut fallback_matches = GuardedVec::new_in(scratch.handle());

    for (dir, identity) in records(store)? {
        let first_line = identity.lines().next();
        let header_fits = first_line == Some(NATIVE_BOOTSTRAP_HEADER)
            || (host.is_some() && first_line == Some(NATIVE_MODULE_HEADER));
        let fits = |prefix: &str, value: Option<&str>| match value {
            Some(want) => identity.lines().any(|line| line.strip_prefix(prefix) == Some(want)),
            None => !identity.lines().any(|line| line.starts_with(prefix)),
        };
        if !header_fits || !fits("target ", host) || !fits("files ", files) || !fits("deps ", deps)
            || !lines.iter().all(|want| identity.lines().any(|l| l == want))
        {
            continue;
        }
        for prefix in ["name ", "version ", "features ", "target ", "files ", "deps ", "build-deps ", PRODUCED_ID_PREFIX] {
            if identity.lines().filter(|line| line.starts_with(prefix)).nth(1).is_some() {
                return Err(ModuleLookupError::Identity {
                    path: dir.join("identity"),
                    error: std::io::Error::new(std::io::ErrorKind::InvalidData, format!("duplicate {prefix}line")),
                });
            }
        }
        if let ModuleFilter::Native(inputs) = filter {
            if !fits("build-deps ", inputs.build_deps) || !fits(PRODUCED_ID_PREFIX, Some(inputs.producer)) {
                continue;
            }
        }
        let record_producer = identity.lines().find_map(|l| l.strip_prefix(PRODUCED_ID_PREFIX));
        let is_self_compiled = identity.lines().any(|l| l == NATIVE_SELF_LINE);
        match (producer, record_producer) {
            (Some(want), Some(got)) if got == want => exact_matches.push((dir, identity)),
            (Some(_), Some(_)) => {}
            (Some(_), None) if is_self_compiled => {
                // Reject legacy pre-fix self-compiled `builder blaze-native` records lacking a
                // `producer <hex>` line so upgraded `blaze` binaries always recompile cleanly.
            }
            (Some(_), None) => fallback_matches.push((dir, identity)),
            (None, None) => exact_matches.push((dir, identity)),
            (None, Some(_)) => {}
        }
    }

    let chosen = if !exact_matches.is_empty() { exact_matches } else { fallback_matches };
    let mut iter = chosen.into_iter();
    let Some(first) = iter.next() else { return Ok(None) };
    match iter.next() {
        Some(second) => Err(ModuleLookupError::Ambiguous { first: first.0, second: second.0 }),
        None => {
            crate::include_reads::verify_sidecar(&first.0).map_err(|error| ModuleLookupError::Identity {
                path: first.0.join(crate::include_reads::SIDECAR),
                error,
            })?;
            Ok(Some(first))
        }
    }
}

/// The unit build-script unit `script` serves: the library (or proc macro) whose
/// `build_script` it is, else the first such unit.
pub fn served(graph: &UnitGraph<'_>, script: UnitId) -> Option<UnitId> {
    let mut first = None;
    for (at, unit) in graph.units.iter().enumerate() {
        if unit.build_script != Some(script) {
            continue;
        }
        let Ok(raw) = u32::try_from(at) else { return None };
        let id = UnitId(raw);
        if matches!(unit.kind, UnitKind::Lib | UnitKind::ProcMacro) {
            return Some(id);
        }
        first.get_or_insert(id);
    }
    first
}

fn build_script<'g, 'u>(graph: &'g UnitGraph<'u>, script: UnitId) -> Result<&'g Unit<'u>, UnitScriptError> {
    graph.units.get(script.index())
        .filter(|unit| unit.kind == UnitKind::BuildScript)
        .ok_or(UnitScriptError::NotAScript { unit: script })
}

fn package(unit: &Unit<'_>) -> String {
    format!("{} {}", unit.name.as_str(), unit.version.as_str())
}

/// `script`'s module loaded and its inputs made: `tree` and `root` are its package's files
/// and what it sees (`script_sandbox::dir_tree` of the workspace with `ScriptRoot::member(dir)`
/// for a member, `mem_tree` with `ScriptRoot::package()` for a fetched package; D96). `deps` is
/// the `links` metadata of the served unit's
/// direct dependencies ([`dep_metadata`] of each of [`links_inputs`]); it is in the
/// environment, so in the run's key.
pub fn prepare<'a>(
    runtime: &ScriptRuntime,
    setting: &Setting<'_>,
    graph: &UnitGraph<'_>,
    script: UnitId,
    tree: Tree,
    root: ScriptRoot,
    deps: &[DepMetadata<'_>],
    alloc: Alloc<'a>,
) -> Result<Prepared<'a>, UnitScriptError> {
    prepare_viewing(runtime, setting, graph, script, tree, root, deps, DepViews::none(), alloc)
}

/// [`prepare`] with `views`, the read-only mounts of the script's `links` dependencies
/// ([`dep_mount::view`], brief S1); `deps` are then the values as the script sees them
/// ([`dep_mount::Viewed::values`]).
pub fn prepare_viewing<'a>(
    runtime: &ScriptRuntime,
    setting: &Setting<'_>,
    graph: &UnitGraph<'_>,
    script: UnitId,
    tree: Tree,
    root: ScriptRoot,
    deps: &[DepMetadata<'_>],
    views: DepViews,
    alloc: Alloc<'a>,
) -> Result<Prepared<'a>, UnitScriptError> {
    prepare_viewing_on(runtime, setting, graph, script, None, tree, root, deps, views, alloc)
}

/// [`prepare_viewing`] for the side whose cfg is `side_cfg` (sorted; `CARGO_CFG_*` and the
/// `OUT_DIR` configuration are made from it): the cfg of the crate of the list the run is for
/// (ruling D115 (2): a macro-side run sees wasm32-wasip1's atoms, with `setting.target` that
/// triple). `None`: the served unit's cfg as the graph holds it.
pub fn prepare_viewing_on<'a>(
    runtime: &ScriptRuntime,
    setting: &Setting<'_>,
    graph: &UnitGraph<'_>,
    script: UnitId,
    side_cfg: Option<&[CfgAtom<'_>]>,
    tree: Tree,
    root: ScriptRoot,
    deps: &[DepMetadata<'_>],
    views: DepViews,
    alloc: Alloc<'a>,
) -> Result<Prepared<'a>, UnitScriptError> {
    let unit = build_script(graph, script)?;
    let package = package(unit);
    let serves = served(graph, script).and_then(|id| graph.units.get(id.index()))
        .ok_or_else(|| UnitScriptError::ServesNothing { package: package.clone() })?;
    let features: Vec<&str> = unit.features.iter().map(|f| f.as_str()).collect();
    let module = module_for_setting(setting, unit.name.as_str(), unit.version.as_str(), &features)
        .map_err(UnitScriptError::Lookup)?
        .ok_or_else(|| UnitScriptError::NoModule {
            package: package.clone(),
            features: features.iter().map(|f| (*f).to_owned()).collect(),
            store: setting.store.to_owned(),
        })?;
    let path = module.join("script.bin");
    let loaded = runtime.load_path(&package, &path).map_err(UnitScriptError::Script)?;
    let facts = PackageFacts {
        name: unit.name.as_str(),
        version: unit.version.as_str(),
        meta: graph.meta_of(unit.package).map(|meta| meta.vars()),
        links: unit.links.as_ref().map(|l| l.as_str()),
    };
    let target_cfg: &[CfgAtom<'_>] = match side_cfg {
        Some(cfg) => cfg,
        None => serves.cfg.as_slice(),
    };
    let given = Given { package: facts, seen: root.seen(), features: unit.features.as_slice(), target_cfg, target: setting.target, host: setting.host, deps };
    let env = blaze_build_script::env(&given, alloc);
    let script = Arc::new(Script {
        package,
        tree,
        root,
        env: owned_env(&env, alloc),
        target: setting.target.to_owned(),
        host: setting.host.to_owned(),
        c_mode: setting.c_mode,
        limits: RunLimits::STANDARD,
        table: Arc::clone(&setting.table),
        probes: setting.probes.as_ref().map(blaze_own::Share::share),
        c_probes: setting.c_probes.as_ref().map(blaze_own::Share::share),
        spawner: None,
        step: blaze_ids::ContentId::default(),
        spawn_setting: Arc::clone(&setting.spawn_setting),
        deps: Arc::new(views),
    });
    Ok(Prepared { loaded, script, env })
}

/// `script`'s outputs, using the same execution tiers as [`crate::native_unit::native_outputs`].
pub fn outputs<'a>(
    _runtime: &ScriptRuntime,
    setting: &Setting<'_>,
    graph: &UnitGraph<'_>,
    script: UnitId,
    tree: Tree,
    root: ScriptRoot,
    deps: &[DepMetadata<'_>],
    alloc: Alloc<'a>,
) -> Result<ScriptRun<'a>, UnitScriptError> {
    // No producers given: a `links` value is refused by name (brief N8), never passed as written.
    outputs_viewing(_runtime, setting, graph, script, tree, root, deps, &[], alloc)
}

/// [`outputs`] for a script whose `links` dependencies' runs are `producers` (each with its
/// `links`), so the paths in `deps` are served natively (laid read-only under the run's folder,
/// brief N8).
pub fn outputs_viewing<'a>(
    runtime: &ScriptRuntime,
    setting: &Setting<'_>,
    graph: &UnitGraph<'_>,
    script: UnitId,
    tree: Tree,
    root: ScriptRoot,
    deps: &[DepMetadata<'_>],
    producers: &[(&str, &DepProducer)],
    alloc: Alloc<'a>,
) -> Result<ScriptRun<'a>, UnitScriptError> {
    outputs_viewing_on(runtime, setting, graph, script, None, tree, root, deps, producers, alloc)
}

/// [`outputs_viewing`] for the side whose cfg is `side_cfg`. Refused when `side_cfg` names a
/// cross-target side (`setting.target != setting.host`, [`UnitScriptError::NativeOnSide`]).
pub fn outputs_viewing_on<'a>(
    _runtime: &ScriptRuntime,
    setting: &Setting<'_>,
    graph: &UnitGraph<'_>,
    script: UnitId,
    side_cfg: Option<&[CfgAtom<'_>]>,
    tree: Tree,
    root: ScriptRoot,
    deps: &[DepMetadata<'_>],
    producers: &[(&str, &DepProducer)],
    alloc: Alloc<'a>,
) -> Result<ScriptRun<'a>, UnitScriptError> {
    let unit = build_script(graph, script)?;
    if side_cfg.is_some() && setting.target != setting.host {
        return Err(UnitScriptError::NativeOnSide { package: package(unit), target: setting.target.to_owned() });
    }
    let serves = served(graph, script).ok_or_else(|| UnitScriptError::ServesNothing { package: package(unit) })?;
    let target = graph.units.get(serves.index()).ok_or_else(|| UnitScriptError::ServesNothing { package: package(unit) })?;
    let target_cfg = side_cfg.unwrap_or(target.cfg.as_slice());
    let placement = NativePlacement { script, serves, because: script, target_cfg };
    with alloc = alloc {
        native_outputs_in(setting, graph, placement, tree, root, deps, producers).map_err(UnitScriptError::Native)
    }
}

/// One run a reading script is served of: a script of its `links` closure ([`links_closure`]),
/// handed as its outputs RECORD (read in place), with the tree its package was served and the
/// root it saw it at. The command hands the `Script` records the drive read for it; an example
/// hands the records of the runs it made; both through [`outputs_given`], the one function that
/// turns them into the reader's `DEP_<LINKS>_*` and what its run is served (a wasm run's mounts,
/// a native run's laid folders), so the two never drift (rule 30).
pub struct GivenRun<'r> {
    pub script: UnitId,
    /// The `links` of the unit it serves.
    pub links: &'r str,
    pub outputs: OutputsRef<'r>,
    pub tree: Tree,
    pub root: ScriptRoot,
    /// A `links` input of the reader itself (its metadata is the reader's `DEP_<LINKS>_*`), not
    /// only upstream of one (whose files serve a forwarded path, brief S1b).
    pub direct: bool,
}

/// What a reading script is given of its closure's runs ([`served_links`]): its `DEP_<LINKS>_*`
/// pairs as the producers' records hold them, and each direct producer, with its own closure
/// upstream, by its `links`.
pub struct ServedLinks<'g> {
    pub deps: Vec<DepMetadata<'g>>,
    pub producers: Vec<(&'g str, DepProducer)>,
}

/// The scripts whose runs `script` is served of: each of its [`links_inputs`] and, walked from
/// those, each of theirs (the transitive closure brief S1b serves a forwarded path from), with
/// the `links` each serves and whether it is a direct input. A work list, no recursion; sorted
/// by unit, each once (a script reached directly and upstream is direct).
/// Invalid dependency IDs invalidate the entire list.
pub fn links_closure<'g>(graph: &'g UnitGraph<'_>, script: UnitId) -> Vec<(UnitId, &'g str, bool)> {
    checked_links_closure(graph, script).unwrap_or_default()
}

fn checked_links_closure<'g>(graph: &'g UnitGraph<'_>, script: UnitId) -> Result<Vec<(UnitId, &'g str, bool)>, UnitScriptError> {
    let mut found = BTreeMap::<UnitId, (&'g str, bool)>::new();
    let target = served(graph, script).and_then(|id| graph.units.get(id.index()));
    let direct = inputs_of(graph, target)?;
    let scratch = blaze_own::Erased::new(direct.allocator());
    let mut stack = GuardedVec::new_in(scratch.handle());
    stack.extend_from_iter(direct.iter().map(|&(unit, links)| (unit, links, true)));
    if stack.is_empty() {
        return Ok(Vec::new());
    }
    let index = served_index(graph);
    while let Some((unit, links, direct)) = stack.pop() {
        match found.get_mut(&unit) {
            Some(seen) => seen.1 |= direct,
            None => {
                found.insert(unit, (links, direct));
                stack.extend_from_iter(inputs_of(graph, index.get(&unit).copied())?.into_iter().map(|(up, links)| (up, links, false)));
            }
        }
    }
    Ok(found.into_iter().map(|(id, (links, direct))| (id, links, direct)).collect())
}

/// The `links` metadata and producers build-script unit `script` is served from `given`, the
/// runs of its [`links_closure`]: each producer made from its record upstream first, so each
/// takes its own inputs' closures ([`DepProducer::closure`], one flatten); the metadata of each
/// direct one is a pair of the reader's environment. A direct `links` input of `script` that
/// `given` lacks is refused naming it ([`UnitScriptError::Dependency`]): a script is never run
/// without a `DEP_<LINKS>_*` cargo gives it (rule 3).
pub fn served_links<'g, 'r: 'g>(graph: &UnitGraph<'_>, script: UnitId, given: &'g [GivenRun<'r>]) -> Result<ServedLinks<'g>, UnitScriptError> {
    let unit = build_script(graph, script)?;
    let missing = |input: UnitId, links: &str| UnitScriptError::Dependency {
        package: package(unit),
        dependency: graph.units.get(input.index()).map(package).unwrap_or_else(|| format!("unit {}", input.index())),
        links: links.to_owned(),
    };
    // Require one run for every reachable producer, with exactly its graph name
    // and visibility. Otherwise even an unrelated record could inject DEP_*.
    let mut runs = BTreeMap::new();
    for run in given {
        if runs.insert(run.script, run).is_some() {
            return Err(missing(run.script, run.links));
        }
    }
    let closure = checked_links_closure(graph, script)?;
    let scratch = blaze_own::Erased::new(closure.allocator());
    let alloc = scratch.handle();
    let mut ids = GuardedVec::with_capacity_in(given.len(), alloc);
    for &(input, links, direct) in &closure {
        if !runs.get(&input).map_or(false, |run| run.links == links && run.direct == direct) {
            return Err(missing(input, links));
        }
        ids.push(input);
    }
    if ids.len() != runs.len() {
        for run in given {
            if ids.binary_search(&run.script).is_err() {
                return Err(missing(run.script, run.links));
            }
        }
    }
    if ids.is_empty() {
        return Ok(ServedLinks { deps: Vec::new(), producers: Vec::new() });
    }
    let index = served_index(graph);
    let order = ordered_scripts(graph, &ids, &index, alloc)?;
    let mut deps: Vec<DepMetadata<'g>> = Vec::new();
    let mut made = BTreeMap::new();
    for id in order {
        let run = runs.get(&id).copied().ok_or(UnitScriptError::NotAScript { unit: id })?;
        if run.direct {
            deps.extend(run.outputs.metadata().map(|(key, value)| DepMetadata { links: run.links, key, value }));
        }
        let mut ups = GuardedVec::new_in(alloc);
        for (up, links) in inputs_of(graph, index.get(&id).copied())? {
            ups.push((links, made.get(&up).ok_or_else(|| missing(up, links))?));
        }
        let upstream = DepProducer::closure(&ups);
        drop(ups);
        made.insert(id, DepProducer::of_record(blaze_own::Share::share(&run.tree), blaze_own::Share::share(&run.root), &run.outputs).with_upstream(upstream));
    }
    let producers = given
        .iter()
        .filter(|run| run.direct)
        .map(|run| made.get(&run.script).cloned().map(|producer| (run.links, producer)).ok_or_else(|| missing(run.script, run.links)))
        .collect::<Result<_, _>>()?;
    Ok(ServedLinks { deps, producers })
}

/// `script`'s outputs for the side whose cfg is `side_cfg` ([`outputs_viewing_on`]), served the
/// runs `given` of its `links` closure ([`served_links`]): THE run a command's `Script` task and
/// the census's exporter both make, wasm or native as [`placed`] says, the producers' files
/// served to either alike.
pub fn outputs_given<'a>(
    runtime: &ScriptRuntime,
    setting: &Setting<'_>,
    graph: &UnitGraph<'_>,
    script: UnitId,
    side_cfg: Option<&[CfgAtom<'_>]>,
    tree: Tree,
    root: ScriptRoot,
    given: &[GivenRun<'_>],
    alloc: Alloc<'a>,
) -> Result<ScriptRun<'a>, UnitScriptError> {
    let served = served_links(graph, script, given)?;
    let mut producers = GuardedVec::with_capacity_in(served.producers.len(), alloc);
    producers.extend_from_iter(served.producers.iter().map(|(links, producer)| (*links, producer)));
    outputs_viewing_on(runtime, setting, graph, script, side_cfg, tree, root, &served.deps, &producers, alloc)
}

/// The build-script units whose metadata `script` is given: for each direct dependency of the
/// unit it serves that has `links` and a build script, that script, with the dependency's
/// `links` (cargo: a package's `cargo::metadata` reaches the scripts of the packages that
/// depend on it directly, as `DEP_<LINKS>_<KEY>`). Sorted by unit, each once.
/// Invalid dependency IDs invalidate the entire list.
pub fn links_inputs<'g>(graph: &'g UnitGraph<'_>, script: UnitId) -> Vec<(UnitId, &'g str)> {
    inputs_of(graph, served(graph, script).and_then(|id| graph.units.get(id.index()))).unwrap_or_default()
}

// Same priority as served(), built once for a traversal of many scripts.
fn served_index<'g, 'u>(graph: &'g UnitGraph<'u>) -> BTreeMap<UnitId, &'g Unit<'u>> {
    let mut index = BTreeMap::new();
    for unit in graph.units.iter() {
        if let Some(script) = unit.build_script {
            let current = index.entry(script).or_insert(unit);
            if matches!(unit.kind, UnitKind::Lib | UnitKind::ProcMacro)
                && !matches!(current.kind, UnitKind::Lib | UnitKind::ProcMacro)
            {
                *current = unit;
            }
        }
    }
    index
}

fn inputs_of<'g>(graph: &'g UnitGraph<'_>, serves: Option<&Unit<'_>>) -> Result<Vec<(UnitId, &'g str)>, UnitScriptError> {
    let Some(serves) = serves else { return Ok(Vec::new()) };
    let mut inputs = Vec::new();
    for dep in serves.deps.iter() {
        let unit = graph.units.get(dep.unit.index()).ok_or(UnitScriptError::NotAScript { unit: dep.unit })?;
        if let (Some(script), Some(links)) = (unit.build_script, unit.links.as_ref()) {
            build_script(graph, script)?;
            inputs.push((script, links.as_str()));
        }
    }
    inputs.sort_unstable();
    inputs.dedup();
    Ok(inputs)
}

/// The build-script units of `graph` in an order where each comes after every script of its
/// [`links_inputs`]: a work list over those edges (Kahn's), ties by unit id, no recursion.
/// If any scripts remain blocked, name one that participates in a cycle.
pub fn links_order(graph: &UnitGraph<'_>) -> Result<Vec<UnitId>, UnitScriptError> {
    let mut scripts = Vec::new();
    for (at, unit) in graph.units.iter().enumerate() {
        if unit.kind == UnitKind::BuildScript {
            let id = u32::try_from(at).map_err(|_| UnitScriptError::NotAScript { unit: UnitId(u32::MAX) })?;
            scripts.push(UnitId(id));
        }
    }
    if scripts.is_empty() {
        return Ok(scripts);
    }
    let index = served_index(graph);
    let scratch = blaze_own::Erased::new(scripts.allocator());
    ordered_scripts(graph, &scripts, &index, scratch.handle())
}

fn ordered_scripts(
    graph: &UnitGraph<'_>,
    scripts: &[UnitId],
    index: &BTreeMap<UnitId, &Unit<'_>>,
    alloc: Alloc<'_>,
) -> Result<Vec<UnitId>, UnitScriptError> {
    let mut inputs = GuardedVec::with_capacity_in(scripts.len(), alloc);
    for id in scripts {
        let mut edges = GuardedVec::new_in(alloc);
        edges.extend_from_iter(inputs_of(graph, index.get(id).copied())?.into_iter().map(|(up, _)| up));
        inputs.push(edges);
    }
    order_after(scripts, &inputs, alloc).map_err(|at| UnitScriptError::LinksCycle {
        package: scripts.get(at).and_then(|id| graph.units.get(id.index())).map(package)
            .unwrap_or_else(|| format!("script at position {at}")),
    })
}

/// `items` ordered so each comes after its `inputs` (those of them among `items`; others are
/// not waited on), ties in the order given. `Err` names the index of an item in a cycle.
fn order_after(
    items: &[UnitId],
    inputs: &[impl core::ops::Deref<Target = [UnitId]>],
    alloc: Alloc<'_>,
) -> Result<Vec<UnitId>, usize> {
    let at = |id: UnitId| items.binary_search(&id).ok();
    let mut waiting = GuardedVec::with_capacity_in(inputs.len(), alloc);
    waiting.extend_from_iter(inputs.iter().map(|i| i.iter().filter(|u| at(**u).is_some()).count()));
    let mut dependents = GuardedVec::with_capacity_in(items.len(), alloc);
    dependents.extend_from_iter(items.iter().map(|_| GuardedVec::new_in(alloc)));
    for (i, ins) in inputs.iter().enumerate() {
        for d in ins.iter().filter_map(|u| at(*u)) {
            dependents.get_mut(d).ok_or(d)?.push(i);
        }
    }
    let mut ready: std::collections::BTreeSet<usize> = waiting.iter().enumerate()
        .filter_map(|(i, count)| (*count == 0).then_some(i)).collect();
    let mut order = Vec::with_capacity(items.len().min(4096));
    while let Some(i) = ready.iter().next().copied() {
        ready.remove(&i);
        order.push(*items.get(i).ok_or(i)?);
        for &d in dependents.get(i).ok_or(i)? {
            let count = waiting.get_mut(d).ok_or(d)?;
            *count = count.checked_sub(1).ok_or(d)?;
            if *count == 0 {
                ready.insert(d);
            }
        }
    }
    let Some(mut stuck) = waiting.iter().position(|w| *w != 0) else { return Ok(order) };
    // A blocked script can merely depend on a cycle. Follow unresolved inputs
    // until one repeats, reusing the now-empty ready set for visited indices.
    while ready.insert(stuck) {
        stuck = inputs.get(stuck).ok_or(stuck)?.iter().filter_map(|id| at(*id))
            .find(|&i| waiting.get(i).is_some_and(|&count| count != 0)).ok_or(stuck)?;
    }
    Err(stuck)
}

/// A dependency's `links` metadata as its dependents' scripts take it: each `cargo::metadata`
/// (or old `cargo:K=V`) pair of its outputs, under its `links`.
pub fn dep_metadata<'o>(links: &'o str, outputs: &'o Outputs<'_>) -> impl Iterator<Item = DepMetadata<'o>> {
    outputs.metadata.iter().map(move |(key, value)| DepMetadata { links, key: key.as_str(), value: value.as_str() })
}

/// Every build-script unit of `graph` run for the unit it serves, in [`links_order`], keyed by
/// that unit: what a reader of the outputs by library takes (blaze-world's `ScriptOutputs`).
/// `files` gives a package's tree and what its script sees (D96), or `None`. A script whose `links` input gave no
/// outputs is not run: it fails naming that dependency.
pub fn outputs_by_served<'a>(
    runtime: &ScriptRuntime,
    setting: &Setting<'_>,
    graph: &UnitGraph<'_>,
    mut files: impl FnMut(&Unit<'_>) -> Option<(Tree, ScriptRoot)>,
    alloc: Alloc<'a>,
) -> (Vec<(UnitId, ScriptRun<'a>)>, Vec<(UnitId, UnitScriptError)>) {
    let (mut done, mut failed): (Vec<(UnitId, ScriptRun<'a>)>, Vec<(UnitId, UnitScriptError)>) = (Vec::new(), Vec::new());
    let order = match links_order(graph) {
        Ok(order) => order,
        Err(error) => return (done, vec![(UnitId(u32::MAX), error)]),
    };
    // Each script's run, by the script unit, for its dependents' metadata; and, for a script
    // whose served unit has `links`, what its dependents' scripts are served of it (brief S1).
    let mut ran_by_script = GuardedVec::<(UnitId, usize)>::new_in(alloc);
    let mut producers = GuardedVec::<(UnitId, DepProducer)>::new_in(alloc);
    for script in order {
        let unit = match build_script(graph, script) {
            Ok(unit) => unit,
            Err(error) => {
                failed.push((script, error));
                continue;
            }
        };
        let Some((serves, target)) = served(graph, script).and_then(|id| graph.units.get(id.index()).map(|target| (id, target))) else {
            failed.push((script, UnitScriptError::ServesNothing { package: package(unit) }));
            continue;
        };
        let mut deps = GuardedVec::new_in(alloc);
        let mut given = GuardedVec::new_in(alloc);
        let mut missing = None;
        for (input, links) in links_inputs(graph, script) {
            let producer = producers.iter().find(|(s, _)| *s == input).map(|(_, producer)| producer);
            let previous = ran_by_script.iter().find(|(s, _)| *s == input).and_then(|(_, at)| done.get(*at));
            match (previous, producer) {
                (Some((_, run)), Some(producer)) => {
                    deps.extend_from_iter(dep_metadata(links, &run.outputs));
                    given.push((links, producer));
                }
                (None, Some(_) | None) | (Some(_), None) => {
                    let dependency = graph.units.get(input.index()).map(package).unwrap_or_else(|| format!("unit {}", input.index()));
                    missing = Some(UnitScriptError::Dependency { package: package(unit), dependency, links: links.to_owned() });
                    break;
                }
            }
        }
        if let Some(error) = missing {
            failed.push((serves, error));
            continue;
        }
        let Some((tree, root)) = files(unit) else {
            failed.push((serves, UnitScriptError::NoFiles { package: package(unit) }));
            continue;
        };
        // Brief S1b: what is upstream of this script, for its readers (a forwarded path).
        let upstream = DepProducer::closure(&given);
        let ran = outputs_viewing(runtime, setting, graph, script, blaze_own::Share::share(&tree), blaze_own::Share::share(&root), &deps, &given, alloc);
        drop(given);
        drop(deps);
        match ran {
            Ok(ran) => {
                if target.links.is_some() {
                    producers.push((script, DepProducer::of(tree, root, &ran.outputs).with_upstream(upstream)));
                }
                ran_by_script.push((script, done.len()));
                done.push((serves, ran));
            }
            Err(error) => failed.push((serves, error)),
        }
    }
    (done, failed)
}

#[cfg(test)]
mod tests {
    use crate::TestValue as _;
    use std::{env, fs, process};

    use blaze_build_script::{Given, Outputs, env::PackageFacts, instr::OutputLimits};
    use blaze_manifest::lock::{Lock, LockId};
    use blaze_unit_graph::scratch as graph_column;
    use blaze_unit_graph::{Resolver, Text, Unit, UnitDep, UnitGraph, UnitId, UnitKind};

    use super::{dep_metadata, order_after};

    /// Two packages: `sys` has `links = "aws-lc"` and prints its include folder both ways;
    /// `user` depends on it directly. `user`'s script runs after `sys`'s and is given
    /// `DEP_AWS_LC_INCLUDE` and `DEP_AWS_LC_CONF`, and a changed value changes its environment
    /// (so its key). The control: without the dependency's metadata neither variable is there.
    #[test]
    fn a_links_dependencys_metadata_reaches_its_dependents_script() {
        let alloc = blaze_own::testing::heap().alloc();
        let printed = b"cargo:include=/workspace/include\ncargo::metadata=conf=fips\ncargo:rustc-cfg=x\n";
        let sys = Outputs::read(printed, "/target/debug/build/sys-0123456789abcdef/out", OutputLimits::DEFAULT, alloc).unwrap_or_else(|e| panic!("{e:?}"));
        let deps = with alloc = alloc {
            let mut deps = crate::guarded::Scratch::new();
            deps.extend_from_iter(dep_metadata("aws-lc", &sys));
            deps
        };
        let given = |deps| Given {
            package: PackageFacts { name: "user", version: "1.0.0", ..PackageFacts::default() },
            seen: blaze_expand::seen::SeenRoot::Package,
            features: &[],
            target_cfg: &[],
            target: "aarch64-apple-darwin",
            host: "aarch64-apple-darwin",
            deps,
        };
        let env = blaze_build_script::env(&given(deps.as_slice()), alloc);
        assert_eq!(env.get("DEP_AWS_LC_INCLUDE"), Some("/workspace/include"));
        assert_eq!(env.get("DEP_AWS_LC_CONF"), Some("fips"));
        let bare = blaze_build_script::env(&given(&[]), alloc);
        assert_eq!(bare.get("DEP_AWS_LC_INCLUDE"), None);
        let other = Outputs::read(b"cargo:include=/workspace/other\n", "/target/debug/build/sys-0123456789abcdef/out", OutputLimits::DEFAULT, alloc).unwrap_or_else(|e| panic!("{e:?}"));
        let changed = with alloc = alloc {
            let mut changed = crate::guarded::Scratch::new();
            changed.extend_from_iter(dep_metadata("aws-lc", &other));
            changed
        };
        assert_ne!(blaze_build_script::env(&given(changed.as_slice()), alloc), env);
        // The order: `user` (unit 3) waits on `sys` (unit 7), though its id is lower; a third
        // script with no inputs keeps its place by id.
        let items = [UnitId(1), UnitId(3), UnitId(7)];
        let inputs = [vec![], vec![UnitId(7)], vec![]];
        assert_eq!(order_after(&items, &inputs, alloc), Ok(vec![UnitId(1), UnitId(7), UnitId(3)]));
        // A cycle is refused, never run in some order.
        let cycle = [vec![UnitId(3)], vec![UnitId(1)], vec![]];
        assert!(order_after(&items, &cycle, alloc).is_err());
        let blocked = [vec![UnitId(3)], vec![UnitId(7)], vec![UnitId(3)]];
        assert_eq!(order_after(&items, &blocked, alloc), Err(1));
    }

    #[test]
    fn bootstrap_lookup_requires_native_bootstrap_header_and_ignores_stale_wasm() {
        let store = env::temp_dir().join(format!("blaze-script-unit-header-test-{}", process::id()));
        let _ = fs::remove_dir_all(&store);

        // Stale v3..v5, wasm32-bootstrap v5, and wasm64 v6..v8 modules are not returned.
        for (dir_name, stale_header) in [
            ("stale-v3", "blaze build-script module 3"),
            ("stale-v4", "blaze build-script module 4"),
            ("stale-v5", "blaze build-script module 5"),
            ("stale-wasm32-v5", "blaze build-script module wasm32 5"),
            ("stale-wasm64-v6", "blaze build-script module wasm64 6"),
            ("stale-wasm64-v7", "blaze build-script module wasm64 7"),
            ("stale-wasm64-v8", "blaze build-script module wasm64 8"),
        ] {
            let stale_dir = store.join(format!("build-script/modules/{dir_name}"));
            fs::create_dir_all(&stale_dir).required("create stale dir");
            fs::write(
                stale_dir.join("identity"),
                format!("{stale_header}\nname demo\nversion 0.1.0\nfeatures \nbuilder blaze-wasm64\n"),
            )
            .required("write stale identity");
        }
        let miss = super::module_of_files_and_deps(&store, "demo", "0.1.0", &[], None, None).required("lookup stale");
        assert_eq!(miss, None, "stale/wasm modules must not match NATIVE_BOOTSTRAP_HEADER ({})", super::NATIVE_BOOTSTRAP_HEADER);

        // Current native bootstrap header placed alongside stale/wasm modules matches uniquely (never Ambiguous).
        let fresh_dir = store.join("build-script/modules/fresh-native-1");
        fs::create_dir_all(&fresh_dir).required("create fresh dir");
        fs::write(
            fresh_dir.join("identity"),
            format!("{}\nname demo\nversion 0.1.0\nfeatures \nbuilder native\n", super::NATIVE_BOOTSTRAP_HEADER),
        )
        .required("write fresh identity");
        let hit = super::module_of_files_and_deps(&store, "demo", "0.1.0", &[], None, None).required("lookup native 1");
        assert_eq!(hit, Some(fresh_dir));

        let _ = fs::remove_dir_all(&store);
    }

    #[test]
    fn native_lookup_keeps_v3_usable_and_ignores_non_v3() {
        let store = env::temp_dir().join(format!("blaze-script-unit-native-header-test-{}", process::id()));
        let _ = fs::remove_dir_all(&store);
        let host = "aarch64-apple-darwin";
        let other_dir = store.join("build-script/modules/non-v3-native");
        fs::create_dir_all(&other_dir).required("create non-v3 native dir");
        fs::write(
            other_dir.join("identity"),
            format!("blaze build-script module 2\nname libproc\nversion 0.14.11\nfeatures \ntarget {host}\nbuilder bootstrap\n"),
        )
        .required("write non-v3 native identity");

        // Non-v3 native record is ignored.
        let miss = super::module_of_native(&store, "libproc", "0.14.11", &[], host, None).required("lookup non-v3 native");
        assert_eq!(miss, None, "non-v3 native module must not match NATIVE_MODULE_HEADER ({})", super::NATIVE_MODULE_HEADER);

        // Existing v3 native record coexisting beside non-v3 matches uniquely (no re-bootstrap, never Ambiguous).
        let v3_dir = store.join("build-script/modules/existing-native-v3");
        fs::create_dir_all(&v3_dir).required("create native v3 dir");
        fs::write(
            v3_dir.join("identity"),
            format!("{}\nname libproc\nversion 0.14.11\nfeatures \ntarget {host}\nbuilder bootstrap\n", super::NATIVE_MODULE_HEADER),
        )
        .required("write native v3 identity");
        let hit = super::module_of_native(&store, "libproc", "0.14.11", &[], host, None).required("lookup native v3");
        assert_eq!(hit.as_ref(), Some(&v3_dir));
        let sidecar = v3_dir.join(crate::include_reads::SIDECAR);
        fs::write(&sidecar, b"broken").required("malformed include manifest");
        let error = super::module_of_native(&store, "libproc", "0.14.11", &[], host, None).expect_err("bad sidecar");
        assert!(matches!(error, super::ModuleLookupError::Identity { path, .. } if path == sidecar));

        let _ = fs::remove_dir_all(&store);
    }

    #[test]
    fn native_lookup_accepts_native_1_bootstrap_header() {
        let store = env::temp_dir().join(format!("blaze-script-unit-native1-header-test-{}", process::id()));
        let _ = fs::remove_dir_all(&store);
        let host = "aarch64-apple-darwin";
        let native1_dir = store.join("build-script/modules/existing-native-1");
        fs::create_dir_all(&native1_dir).required("create native 1 dir");
        fs::write(
            native1_dir.join("identity"),
            format!("{}\nname reth-mdbx-sys\nversion 2.11.0\nfeatures \ntarget {host}\n", super::NATIVE_BOOTSTRAP_HEADER),
        )
        .required("write native 1 identity");
        let hit = super::module_of_native_files(&store, "reth-mdbx-sys", "2.11.0", &[], host, None, None).required("lookup native 1");
        assert_eq!(hit, Some(native1_dir));

        let _ = fs::remove_dir_all(&store);
    }

    /// Causal regression for Issue #3075 (Rule 21, Rule 23):
    /// - Upgraded `blaze` binaries (`producer_b`) MUST NOT reuse stale untagged or older-producer
    ///   (`producer_a`) self-compiled `builder blaze-native` build-script modules.
    /// - Distinct `ProducerId<Scripts>` records coexisting in `~/.blaze/build-script/modules/`
    ///   NEVER collide with `ModuleLookupError::Ambiguous`.
    /// - Untagged bootstrap/test fixtures (non-`blaze-native`) stay accepted when no exact
    ///   producer-tagged record exists, and yield to an exact producer match without `Ambiguous`.
    /// - Duplicate records sharing the SAME `producer` still fail loudly as `Ambiguous`.
    #[test]
    fn native_self_compiled_build_script_modules_are_isolated_by_producer_id() {
        let store = env::temp_dir().join(format!("blaze-script-unit-producer-id-test-{}", process::id()));
        let _ = fs::remove_dir_all(&store);
        let host = "x86_64-unknown-linux-gnu";
        let prod_a = "1111111111111111111111111111111111111111111111111111111111111111";
        let prod_b = "2222222222222222222222222222222222222222222222222222222222222222";
        let prod_c = "3333333333333333333333333333333333333333333333333333333333333333";

        // 1. Legacy pre-fix self-compiled `builder blaze-native` record lacking a `producer` line
        //    must NEVER be reused by a producer-keyed lookup.
        let stale_dir = store.join("build-script/modules/stale-unkeyed-blaze-native");
        fs::create_dir_all(&stale_dir).required("create stale dir");
        fs::write(
            stale_dir.join("identity"),
            format!(
                "{}\nname serde\nversion 1.0.219\nfeatures default,std\ntarget {host}\ntoolchain nightly-2026-10-27\n{}\n",
                super::NATIVE_BOOTSTRAP_HEADER,
                super::NATIVE_SELF_LINE,
            ),
        )
        .required("write stale identity");
        assert_eq!(
            super::module_of_native_files(&store, "serde", "1.0.219", &["std", "default"], host, None, Some(prod_a))
                .required("lookup stale with prod_a"),
            None,
            "producer-keyed lookup must miss legacy untagged `builder blaze-native` record"
        );

        // 2. Publish `prod_a` and `prod_b` side-by-side beside the stale record: each producer hits
        //    ONLY its own record, `prod_c` misses cleanly, and zero `Ambiguous` collisions occur.
        let dir_a = store.join("build-script/modules/self-prod-a");
        fs::create_dir_all(&dir_a).required("create dir_a");
        fs::write(
            dir_a.join("identity"),
            format!(
                "{}\nname serde\nversion 1.0.219\nfeatures default,std\ntarget {host}\ntoolchain nightly-2026-10-27\n{}{prod_a}\n{}\n",
                super::NATIVE_BOOTSTRAP_HEADER,
                super::PRODUCED_ID_PREFIX,
                super::NATIVE_SELF_LINE,
            ),
        )
        .required("write dir_a identity");

        let dir_b = store.join("build-script/modules/self-prod-b");
        fs::create_dir_all(&dir_b).required("create dir_b");
        fs::write(
            dir_b.join("identity"),
            format!(
                "{}\nname serde\nversion 1.0.219\nfeatures default,std\ntarget {host}\ntoolchain nightly-2026-10-27\n{}{prod_b}\n{}\n",
                super::NATIVE_BOOTSTRAP_HEADER,
                super::PRODUCED_ID_PREFIX,
                super::NATIVE_SELF_LINE,
            ),
        )
        .required("write dir_b identity");

        assert_eq!(
            super::module_of_native(&store, "serde", "1.0.219", &["default", "std"], host, Some(prod_a))
                .required("lookup prod_a"),
            Some(dir_a.clone()),
            "prod_a must hit its own cached build-script module"
        );
        assert_eq!(
            super::module_of_native(&store, "serde", "1.0.219", &["default", "std"], host, Some(prod_b))
                .required("lookup prod_b"),
            Some(dir_b.clone()),
            "prod_b must hit its own cached build-script module"
        );
        assert_eq!(
            super::module_of_native(&store, "serde", "1.0.219", &["default", "std"], host, Some(prod_c))
                .required("lookup prod_c"),
            None,
            "upgraded prod_c must miss prod_a and prod_b records"
        );

        // 3. Path-package `files <hex>` lookup is also isolated by `producer`.
        let files_hex = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
        let path_a = store.join("build-script/modules/path-prod-a");
        fs::create_dir_all(&path_a).required("create path_a");
        fs::write(
            path_a.join("identity"),
            format!(
                "{}\nname local-pkg\nversion 0.1.0\nfeatures \ntarget {host}\nfiles {files_hex}\n{}{prod_a}\n{}\n",
                super::NATIVE_BOOTSTRAP_HEADER,
                super::PRODUCED_ID_PREFIX,
                super::NATIVE_SELF_LINE,
            ),
        )
        .required("write path_a");
        assert_eq!(
            super::module_of_native_files(&store, "local-pkg", "0.1.0", &[], host, Some(files_hex), Some(prod_a))
                .required("lookup path prod_a"),
            Some(path_a.clone())
        );
        assert_eq!(
            super::module_of_native_files(&store, "local-pkg", "0.1.0", &[], host, Some(files_hex), Some(prod_b))
                .required("lookup path prod_b"),
            None,
            "path-package build script under prod_a must not be reused by prod_b"
        );

        // Exact admission resolves distinct build closures before ambiguity.
        let other = store.join("build-script/modules/path-prod-a-other-deps");
        fs::create_dir_all(&other).required("create second closure");
        let identity = fs::read_to_string(path_a.join("identity")).required("read path identity");
        fs::write(other.join("identity"), format!("{identity}build-deps {prod_b}\n")).required("write second closure");
        let exact = |build_deps: Option<&str>| super::module_of_native_inputs(
            &store, "local-pkg", "0.1.0", &[], host,
            super::NativeInputs { files: Some(files_hex), build_deps, producer: prod_a },
        ).required("lookup closure").map(|(dir, _)| dir);
        assert_eq!(exact(None), Some(path_a));
        assert_eq!(exact(Some(prod_b)), Some(other));
        assert_eq!(exact(Some(prod_c)), None);

        // 4. Untagged bootstrap fixture (`builder bootstrap`) is accepted by `prod_c` when no
        //    exact `prod_c` record exists, yet yields to exact `prod_a` without `Ambiguous`.
        let boot_dir = store.join("build-script/modules/bootstrap-fixture");
        fs::create_dir_all(&boot_dir).required("create boot_dir");
        fs::write(
            boot_dir.join("identity"),
            format!(
                "{}\nname serde\nversion 1.0.219\nfeatures default,std\ntarget {host}\nbuilder bootstrap\n",
                super::NATIVE_MODULE_HEADER,
            ),
        )
        .required("write boot_dir");
        assert!(super::module_of_native_inputs(
            &store, "serde", "1.0.219", &["default", "std"], host,
            super::NativeInputs { files: None, build_deps: None, producer: prod_c },
        ).required("lookup exact producer").is_none());
        assert_eq!(
            super::module_of_native(&store, "serde", "1.0.219", &["default", "std"], host, Some(prod_c))
                .required("prod_c falls back to bootstrap fixture"),
            Some(boot_dir)
        );
        assert_eq!(
            super::module_of_native(&store, "serde", "1.0.219", &["default", "std"], host, Some(prod_a))
                .required("prod_a prefers exact producer match over bootstrap fixture"),
            Some(dir_a)
        );

        // 5. Two duplicate records with the SAME `producer` still fail loudly with `Ambiguous`.
        let dup_a = store.join("build-script/modules/self-prod-a-dup");
        fs::create_dir_all(&dup_a).required("create dup_a");
        fs::write(
            dup_a.join("identity"),
            format!(
                "{}\nname serde\nversion 1.0.219\nfeatures default,std\ntarget {host}\n{}{prod_a}\n{}\n",
                super::NATIVE_BOOTSTRAP_HEADER,
                super::PRODUCED_ID_PREFIX,
                super::NATIVE_SELF_LINE,
            ),
        )
        .required("write dup_a");
        assert!(
            matches!(
                super::module_of_native(&store, "serde", "1.0.219", &["default", "std"], host, Some(prod_a)),
                Err(super::ModuleLookupError::Ambiguous { .. })
            ),
            "two records with identical producer must refuse as Ambiguous"
        );

        let _ = fs::remove_dir_all(&store);
    }

    #[test]
    fn script_deps_digest_covers_wasm64_only_lock_closure_deps() {
        use blaze_manifest::lock::{Lock, LockId};
        use blaze_unit_graph::{Resolver, Text, Unit, UnitDep, UnitGraph, UnitKind};
        let alloc = blaze_own::testing::heap().alloc();

        let mk_lock = |errno_sum: &str| {
            format!(
                "version = 4\n\n\
                 [[package]]\nname = \"app\"\nversion = \"0.1.0\"\ndependencies = [\"rustix\"]\n\n\
                 [[package]]\nname = \"rustix\"\nversion = \"1.1.4\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"\nchecksum = \"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\"\ndependencies = [\"errno\"]\n\n\
                 [[package]]\nname = \"errno\"\nversion = \"0.3.14\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"\nchecksum = \"{errno_sum}\"\n"
            )
        };
        let lock_a_text = mk_lock("1111111111111111111111111111111111111111111111111111111111111111");
        let lock_b_text = mk_lock("2222222222222222222222222222222222222222222222222222222222222222");
        let lock_a = Lock::read(lock_a_text.as_bytes(), alloc).required("lock_a");
        let lock_b = Lock::read(lock_b_text.as_bytes(), alloc).required("lock_b");

        // Host Linux UnitGraph has app(BuildScript) -> rustix(Lib), with NO `errno` unit!
        let mut bs_deps = graph_column(alloc);
        bs_deps.push(UnitDep { name: Text::from_str_in("rustix", alloc), unit: UnitId(1) });
        let mut units = graph_column(alloc);
        units.push(Unit {
            package: LockId(0),
            name: Text::from_str_in("app", alloc),
            version: Text::from_str_in("0.1.0", alloc),
            kind: UnitKind::BuildScript,
            for_host: true,
            feature_side: blaze_unit_graph::HostFeatureSide::Target,
            edition: edition::PackageEdition::of_manifest("2021").required("2021"),
            crate_name: Text::from_str_in("build_script_build", alloc),
            root: Text::from_str_in("build.rs", alloc),
            features: graph_column(alloc),
            cfg: graph_column(alloc),
            deps: bs_deps,
            build_script: None,
            links: None,
        });
        units.push(Unit {
            package: LockId(1),
            name: Text::from_str_in("rustix", alloc),
            version: Text::from_str_in("1.1.4", alloc),
            kind: UnitKind::Lib,
            for_host: true,
            feature_side: blaze_unit_graph::HostFeatureSide::Host,
            edition: edition::PackageEdition::of_manifest("2021").required("2021"),
            crate_name: Text::from_str_in("rustix", alloc),
            root: Text::from_str_in("src/lib.rs", alloc),
            features: graph_column(alloc),
            cfg: graph_column(alloc),
            deps: graph_column(alloc),
            build_script: None,
            links: None,
        });
        let graph = UnitGraph { units, resolver: Resolver::V2, meta: graph_column(alloc), left_out: graph_column(alloc) };

        let d1 = super::script_deps_digest(&graph, None, &lock_a, UnitId(0), |_| None)
            .required("frame ok")
            .required("digest a");
        let d2 = super::script_deps_digest(&graph, None, &lock_b, UnitId(0), |_| None)
            .required("frame ok")
            .required("digest b");
        assert_ne!(d1, d2, "script_deps_digest must change when a wasm64-only transitive locked dep (`errno`) changes");

        let mut graph = graph;
        for index in [0usize, 1] {
            let original = graph.units[index].package;
            graph.units[index].package = LockId(3);
            assert!(matches!(
                super::script_deps_digest(&graph, None, &lock_a, UnitId(0), |_| None),
                Err(super::DepsDigestError::InvalidPackage(LockId(3)))
            ));
            graph.units[index].package = original;
        }
    }

    #[test]
    fn script_deps_digest_covers_direct_wasi_only_build_dep_even_when_host_deps_empty() {
        use blaze_manifest::lock::{Lock, LockId};
        use blaze_unit_graph::{Resolver, Text, Unit, UnitDep, UnitGraph, UnitKind};
        let alloc = blaze_own::testing::heap().alloc();

        // Case A: `app`'s ONLY build-dep is a WASI-only dep `wasi_only`, so host `Unit.deps` is EMPTY!
        let mk_lock_only = |wasi_sum: &str| {
            format!(
                "version = 4\n\n\
                 [[package]]\nname = \"app\"\nversion = \"0.1.0\"\ndependencies = [\"wasi_only\"]\n\n\
                 [[package]]\nname = \"wasi_only\"\nversion = \"0.1.0\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"\nchecksum = \"{wasi_sum}\"\n"
            )
        };
        let lock_only_a_txt = mk_lock_only("1111111111111111111111111111111111111111111111111111111111111111");
        let lock_only_b_txt = mk_lock_only("2222222222222222222222222222222222222222222222222222222222222222");
        let lock_only_a = Lock::read(lock_only_a_txt.as_bytes(), alloc).required("lock_only_a");
        let lock_only_b = Lock::read(lock_only_b_txt.as_bytes(), alloc).required("lock_only_b");

        let mut units_empty = graph_column(alloc);
        units_empty.push(Unit {
            package: LockId(0),
            name: Text::from_str_in("app", alloc),
            version: Text::from_str_in("0.1.0", alloc),
            kind: UnitKind::BuildScript,
            for_host: true,
            feature_side: blaze_unit_graph::HostFeatureSide::Target,
            edition: edition::PackageEdition::of_manifest("2021").required("2021"),
            crate_name: Text::from_str_in("build_script_build", alloc),
            root: Text::from_str_in("build.rs", alloc),
            features: graph_column(alloc),
            cfg: graph_column(alloc),
            deps: graph_column(alloc),
            build_script: None,
            links: None,
        });
        let graph_empty = UnitGraph { units: units_empty, resolver: Resolver::V2, meta: graph_column(alloc), left_out: graph_column(alloc) };
        let only_a = super::script_deps_digest(&graph_empty, None, &lock_only_a, UnitId(0), |_| None)
            .required("frame ok")
            .required("must return Some even when host Unit.deps is empty");
        let only_b = super::script_deps_digest(&graph_empty, None, &lock_only_b, UnitId(0), |_| None)
            .required("frame ok")
            .required("must return Some for lock b");
        assert_ne!(only_a, only_b, "digest must change when the sole WASI-only direct build-dep changes");

        // Control: when `app` truly has NO lock deps at all, still returns `Ok(None)`.
        let lock_none = Lock::read(b"version = 4\n\n[[package]]\nname = \"app\"\nversion = \"0.1.0\"\n", alloc).required("lock_none");
        assert_eq!(super::script_deps_digest(&graph_empty, None, &lock_none, UnitId(0), |_| None).required("frame ok"), None);

        // Case B: `app` has a host-active build-dep `host_dep`, a WASI-only direct path build-dep
        // `wasi_path` (resolved in `wasm_graph`), AND a normal workspace member dep `normal_dep`
        // (present in `Cargo.lock` of `app` but NOT a build-dep). Editing `wasi_path` MUST change
        // the digest via `wasm_graph`, while editing `normal_dep` MUST NEVER invoke `path_files`
        // or change the digest (Rule 21: `UnitGraph`'s key does not hash normal deps -> prevents
        // `TwoValues`; Rule 60: editing normal workspace crates never invalidates `build.rs`).
        let lock_sib_txt = "version = 4\n\n\
            [[package]]\nname = \"app\"\nversion = \"0.1.0\"\ndependencies = [\"host_dep\", \"normal_dep\", \"wasi_path\"]\n\n\
            [[package]]\nname = \"host_dep\"\nversion = \"0.1.0\"\ndependencies = [\"dev_dep\"]\n\n\
            [[package]]\nname = \"wasi_path\"\nversion = \"0.1.0\"\n\n\
            [[package]]\nname = \"normal_dep\"\nversion = \"0.1.0\"\n\n\
            [[package]]\nname = \"dev_dep\"\nversion = \"0.1.0\"\n";
        let lock_sib = Lock::read(lock_sib_txt.as_bytes(), alloc).required("lock_sib");
        let mk_unit = |pkg: u32, name: &str, kind: UnitKind<'static>, deps: &[(&str, u32)]| {
            let mut udeps = graph_column(alloc);
            for &(dname, uid) in deps {
                udeps.push(UnitDep { name: Text::from_str_in(dname, alloc), unit: UnitId(uid) });
            }
            Unit {
                package: LockId(pkg),
                name: Text::from_str_in(name, alloc),
                version: Text::from_str_in("0.1.0", alloc),
                kind,
                for_host: true,
                feature_side: blaze_unit_graph::HostFeatureSide::Target,
                edition: edition::PackageEdition::of_manifest("2021").required("2021"),
                crate_name: Text::from_str_in(name, alloc),
                root: Text::from_str_in(if name == "app" { "build.rs" } else { "src/lib.rs" }, alloc),
                features: graph_column(alloc),
                cfg: graph_column(alloc),
                deps: udeps,
                build_script: None,
                links: None,
            }
        };
        let mut units_sib = graph_column(alloc);
        units_sib.push(mk_unit(0, "app", UnitKind::BuildScript, &[("host_dep", 1)]));
        units_sib.push(mk_unit(1, "host_dep", UnitKind::Lib, &[]));
        let graph_sib = UnitGraph { units: units_sib, resolver: Resolver::V2, meta: graph_column(alloc), left_out: graph_column(alloc) };

        let mut wg_sib_units = graph_column(alloc);
        wg_sib_units.push(mk_unit(0, "app", UnitKind::BuildScript, &[("host_dep", 1), ("wasi_path", 2)]));
        wg_sib_units.push(mk_unit(1, "host_dep", UnitKind::Lib, &[]));
        wg_sib_units.push(mk_unit(2, "wasi_path", UnitKind::Lib, &[]));
        let wg_sib = UnitGraph { units: wg_sib_units, resolver: Resolver::V2, meta: graph_column(alloc), left_out: graph_column(alloc) };

        // With `wasm_graph`, `wasi_path` is hashed and changes the digest, while `normal_dep` (3)
        // and `dev_dep` (4) are never even passed to `path_files`.
        let sib_a = super::script_deps_digest(&graph_sib, Some(&wg_sib), &lock_sib, UnitId(0), |id| match id {
            LockId(1) => Some("host-v1".into()),
            LockId(2) => Some("wasi-v1".into()),
            LockId(3) | LockId(4) => panic!("must never hash normal/dev path dep {id:?} when wasm_graph is present"),
            LockId(_) => None,
        })
        .required("frame ok")
        .required("sib a");
        let sib_b = super::script_deps_digest(&graph_sib, Some(&wg_sib), &lock_sib, UnitId(0), |id| match id {
            LockId(1) => Some("host-v1".into()),
            LockId(2) => Some("wasi-v2".into()),
            LockId(3) | LockId(4) => panic!("must never hash normal/dev path dep {id:?} when wasm_graph is present"),
            LockId(_) => None,
        })
        .required("frame ok")
        .required("sib b");
        assert_ne!(sib_a, sib_b, "digest must change when a sibling direct WASI-only path build-dep changes");

        // Without `wasm_graph` (minimal toolchain fallback), `normal_dep` (3) and `dev_dep` (4)
        // must STILL never be passed to `path_files` (Rule 21: prevents `TwoValues` when normal
        // or dev workspace crates are edited).
        assert!(matches!(
            super::script_deps_digest(&graph_sib, None, &lock_sib, UnitId(0), |_| None),
            Err(super::DepsDigestError::Path { package: LockId(1), .. })
        ));
        let no_wg_a = super::script_deps_digest(&graph_sib, None, &lock_sib, UnitId(0), |id| match id {
            LockId(1) => Some("host-v1".into()),
            LockId(3) | LockId(4) => panic!("must never hash normal/dev path dep {id:?} outside active_graph"),
            LockId(_) => None,
        })
        .required("frame ok")
        .required("no_wg_a");
        let no_wg_b = super::script_deps_digest(&graph_sib, None, &lock_sib, UnitId(0), |id| match id {
            LockId(1) => Some("host-v2".into()),
            LockId(3) | LockId(4) => panic!("must never hash normal/dev path dep {id:?} outside active_graph"),
            LockId(_) => None,
        })
        .required("frame ok")
        .required("no_wg_b");
        assert_ne!(no_wg_a, no_wg_b, "editing actual host build-dep must still move digest without wasm_graph");

        // Case C: when `wasm_graph` toggles a WASI-only dep feature (e.g. unified from a sibling),
        // `script_deps_digest` changes even when host `UnitGraph` and `Cargo.lock` are identical!
        let mk_wg = |wasi_feats: &[&str]| {
            let mut wg_bs_deps = graph_column(alloc);
            wg_bs_deps.push(UnitDep { name: Text::from_str_in("wasi_only", alloc), unit: UnitId(1) });
            let mut wf = graph_column(alloc);
            for f in wasi_feats {
                wf.push(Text::from_str_in(f, alloc));
            }
            let mut u = graph_column(alloc);
            u.push(Unit {
                package: LockId(0),
                name: Text::from_str_in("app", alloc),
                version: Text::from_str_in("0.1.0", alloc),
                kind: UnitKind::BuildScript,
                for_host: true,
                feature_side: blaze_unit_graph::HostFeatureSide::Target,
                edition: edition::PackageEdition::of_manifest("2021").required("2021"),
                crate_name: Text::from_str_in("build_script_build", alloc),
                root: Text::from_str_in("build.rs", alloc),
                features: graph_column(alloc),
                cfg: graph_column(alloc),
                deps: wg_bs_deps,
                build_script: None,
                links: None,
            });
            u.push(Unit {
                package: LockId(1),
                name: Text::from_str_in("wasi_only", alloc),
                version: Text::from_str_in("0.1.0", alloc),
                kind: UnitKind::Lib,
                for_host: true,
                feature_side: blaze_unit_graph::HostFeatureSide::Host,
                edition: edition::PackageEdition::of_manifest("2021").required("2021"),
                crate_name: Text::from_str_in("wasi_only", alloc),
                root: Text::from_str_in("src/lib.rs", alloc),
                features: wf,
                cfg: graph_column(alloc),
                deps: graph_column(alloc),
                build_script: None,
                links: None,
            });
            UnitGraph { units: u, resolver: Resolver::V2, meta: graph_column(alloc), left_out: graph_column(alloc) }
        };
        let wg_on = mk_wg(&["extra_wasi"]);
        let wg_off = mk_wg(&[]);
        let feat_on = super::script_deps_digest(&graph_empty, Some(&wg_on), &lock_only_a, UnitId(0), |_| None)
            .required("frame ok")
            .required("feat_on");
        let feat_off = super::script_deps_digest(&graph_empty, Some(&wg_off), &lock_only_a, UnitId(0), |_| None)
            .required("frame ok")
            .required("feat_off");
        assert_ne!(feat_on, feat_off, "script_deps_digest must change when a WASI-only dep feature toggles in wasm_graph");
    }

    #[test]
    fn script_deps_digest_distinguishes_same_name_version_different_source_feature_swap() {
        use blaze_manifest::lock::{Lock, LockId};
        use blaze_unit_graph::{Resolver, Text, Unit, UnitDep, UnitGraph, UnitKind};
        let alloc = blaze_own::testing::heap().alloc();

        let lock_text = "version = 4\n\n\
            [[package]]\nname = \"app\"\nversion = \"0.1.0\"\ndependencies = [\n \"dup 0.1.0 (registry+https://github.com/rust-lang/crates.io-index)\",\n \"dup 0.1.0 (git+https://example.com/dup.git#aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa)\",\n]\n\n\
            [[package]]\nname = \"dup\"\nversion = \"0.1.0\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"\nchecksum = \"1111111111111111111111111111111111111111111111111111111111111111\"\n\n\
            [[package]]\nname = \"dup\"\nversion = \"0.1.0\"\nsource = \"git+https://example.com/dup.git#aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\"\n";
        let lock = Lock::read(lock_text.as_bytes(), alloc).required("lock");

        let mk_graph = |feats_reg: &[&str], feats_git: &[&str]| {
            let mut bs_deps = graph_column(alloc);
            bs_deps.push(UnitDep { name: Text::from_str_in("dup_reg", alloc), unit: UnitId(1) });
            bs_deps.push(UnitDep { name: Text::from_str_in("dup_git", alloc), unit: UnitId(2) });
            let mk_feats = |fs: &[&str]| {
                let mut v = graph_column(alloc);
                for f in fs {
                    v.push(Text::from_str_in(f, alloc));
                }
                v
            };
            let mut units = graph_column(alloc);
            units.push(Unit {
                package: LockId(0),
                name: Text::from_str_in("app", alloc),
                version: Text::from_str_in("0.1.0", alloc),
                kind: UnitKind::BuildScript,
                for_host: true,
                feature_side: blaze_unit_graph::HostFeatureSide::Target,
                edition: edition::PackageEdition::of_manifest("2021").required("2021"),
                crate_name: Text::from_str_in("build_script_build", alloc),
                root: Text::from_str_in("build.rs", alloc),
                features: graph_column(alloc),
                cfg: graph_column(alloc),
                deps: bs_deps,
                build_script: None,
                links: None,
            });
            units.push(Unit {
                package: LockId(1),
                name: Text::from_str_in("dup", alloc),
                version: Text::from_str_in("0.1.0", alloc),
                kind: UnitKind::Lib,
                for_host: true,
                feature_side: blaze_unit_graph::HostFeatureSide::Host,
                edition: edition::PackageEdition::of_manifest("2021").required("2021"),
                crate_name: Text::from_str_in("dup", alloc),
                root: Text::from_str_in("src/lib.rs", alloc),
                features: mk_feats(feats_reg),
                cfg: graph_column(alloc),
                deps: graph_column(alloc),
                build_script: None,
                links: None,
            });
            units.push(Unit {
                package: LockId(2),
                name: Text::from_str_in("dup", alloc),
                version: Text::from_str_in("0.1.0", alloc),
                kind: UnitKind::Lib,
                for_host: true,
                feature_side: blaze_unit_graph::HostFeatureSide::Host,
                edition: edition::PackageEdition::of_manifest("2021").required("2021"),
                crate_name: Text::from_str_in("dup", alloc),
                root: Text::from_str_in("src/lib.rs", alloc),
                features: mk_feats(feats_git),
                cfg: graph_column(alloc),
                deps: graph_column(alloc),
                build_script: None,
                links: None,
            });
            UnitGraph { units, resolver: Resolver::V2, meta: graph_column(alloc), left_out: graph_column(alloc) }
        };

        let host_empty = {
            let mut units = graph_column(alloc);
            units.push(Unit {
                package: LockId(0),
                name: Text::from_str_in("app", alloc),
                version: Text::from_str_in("0.1.0", alloc),
                kind: UnitKind::BuildScript,
                for_host: true,
                feature_side: blaze_unit_graph::HostFeatureSide::Target,
                edition: edition::PackageEdition::of_manifest("2021").required("2021"),
                crate_name: Text::from_str_in("build_script_build", alloc),
                root: Text::from_str_in("build.rs", alloc),
                features: graph_column(alloc),
                cfg: graph_column(alloc),
                deps: graph_column(alloc),
                build_script: None,
                links: None,
            });
            UnitGraph { units, resolver: Resolver::V2, meta: graph_column(alloc), left_out: graph_column(alloc) }
        };
        let wg_ab = mk_graph(&["feat_a"], &["feat_b"]);
        let wg_ba = mk_graph(&["feat_b"], &["feat_a"]);
        let d_ab = super::script_deps_digest(&host_empty, Some(&wg_ab), &lock, UnitId(0), |_| None)
            .required("frame ok")
            .required("d_ab");
        let d_ba = super::script_deps_digest(&host_empty, Some(&wg_ba), &lock, UnitId(0), |_| None)
            .required("frame ok")
            .required("d_ba");
        assert_ne!(
            d_ab, d_ba,
            "swapping features A and B between two same-name/version packages from different sources must change script_deps_digest"
        );
    }

    fn new_lock_scratch<'a>(alloc: blaze_own::Alloc<'a>) -> crate::guarded::Scratch<'a, LockId> {
        with alloc = alloc { crate::guarded::Scratch::new() }
    }

    fn push_lock_id(out: &mut crate::guarded::Scratch<'_, LockId>, id: LockId, alloc: blaze_own::Alloc<'_>) {
        with alloc = alloc { out.push(id); }
    }

    #[test]
    fn script_deps_digest_scopes_to_build_deps_when_wasm_graph_present_and_memoizes_path_files() {
        let alloc = blaze_own::testing::heap().alloc();

        // Lock packages:
        //   0: app (depends on build_dep_direct, normal_or_dev_path in flat Cargo.lock deps)
        //   1: build_dep_direct (path, depends on build_dep_trans)
        //   2: build_dep_trans (path)
        //   3: normal_or_dev_path (path — normal/dev dep of app, NOT a build-dependency!)
        //   4: dep_bs_helper (path — build-dep of build_dep_direct's own build.rs)
        let lock_txt = "version = 4\n\n\
            [[package]]\nname = \"app\"\nversion = \"0.1.0\"\ndependencies = [\"build_dep_direct\", \"normal_or_dev_path\"]\n\n\
            [[package]]\nname = \"build_dep_direct\"\nversion = \"0.1.0\"\ndependencies = [\"build_dep_trans\", \"dep_bs_helper\"]\n\n\
            [[package]]\nname = \"build_dep_trans\"\nversion = \"0.1.0\"\n\n\
            [[package]]\nname = \"normal_or_dev_path\"\nversion = \"0.1.0\"\n\n\
            [[package]]\nname = \"dep_bs_helper\"\nversion = \"0.1.0\"\n";
        let lock = Lock::read(lock_txt.as_bytes(), alloc).required("lock");

        let mk_unit = |pkg: u32, name: &str, kind: UnitKind<'static>, feats: &[&str], deps: &[(&str, u32)], bs: Option<u32>| {
            let mut d = graph_column(alloc);
            for &(dn, du) in deps {
                d.push(UnitDep { name: Text::from_str_in(dn, alloc), unit: UnitId(du) });
            }
            let mut f = graph_column(alloc);
            for &feat in feats {
                f.push(Text::from_str_in(feat, alloc));
            }
            let root = if kind == UnitKind::BuildScript { "build.rs" } else { "src/lib.rs" };
            Unit {
                package: LockId(pkg),
                name: Text::from_str_in(name, alloc),
                version: Text::from_str_in("0.1.0", alloc),
                kind,
                for_host: true,
                feature_side: blaze_unit_graph::HostFeatureSide::Target,
                edition: edition::PackageEdition::of_manifest("2021").required("2021"),
                crate_name: Text::from_str_in(name, alloc),
                root: Text::from_str_in(root, alloc),
                features: f,
                cfg: graph_column(alloc),
                deps: d,
                build_script: bs.map(UnitId),
                links: None,
            }
        };

        // Negative control 1: std-only build.rs with ZERO build-dependencies in wasm_graph,
        // even though Cargo.lock lists path dependencies on `app`.
        let mut units_zero = graph_column(alloc);
        units_zero.push(mk_unit(0, "app", UnitKind::BuildScript, &[], &[], None));
        let graph_zero = UnitGraph { units: units_zero, resolver: Resolver::V2, meta: graph_column(alloc), left_out: graph_column(alloc) };
        let mut zero_calls = new_lock_scratch(alloc);
        let zero_digest = super::script_deps_digest(&graph_zero, Some(&graph_zero), &lock, UnitId(0), |id| {
            push_lock_id(&mut zero_calls, id, alloc);
            Some(format!("digest-{}", id.0))
        })
        .required("frame ok");
        assert_eq!(zero_digest, None, "std-only build.rs with zero build-deps must return None when wasm_graph is present");
        assert!(zero_calls.is_empty(), "zero build-deps must never hash normal/dev path deps in Cargo.lock");

        // Positive + Negative control 2:
        //   0: app BuildScript -> [1 (build_dep_direct), 5 (second unit of build_dep_direct with extra feature)]
        //   1: build_dep_direct Lib -> [2 (build_dep_trans)], build_script = Some(3)
        //   2: build_dep_trans Lib -> []
        //   3: build_dep_direct BuildScript -> [4 (dep_bs_helper)]
        //   4: dep_bs_helper Lib -> []
        //   5: build_dep_direct Lib (feat "extra") -> [2 (build_dep_trans)]
        // Note: LockId(3) (`normal_or_dev_path`) is in `app`'s Cargo.lock deps, NOT in the build-dep closure!
        let mut units = graph_column(alloc);
        units.push(mk_unit(0, "app", UnitKind::BuildScript, &[], &[("build_dep_direct", 1), ("build_dep_direct_extra", 5)], None));
        units.push(mk_unit(1, "build_dep_direct", UnitKind::Lib, &[], &[("build_dep_trans", 2)], Some(3)));
        units.push(mk_unit(2, "build_dep_trans", UnitKind::Lib, &[], &[], None));
        units.push(mk_unit(1, "build_dep_direct", UnitKind::BuildScript, &[], &[("dep_bs_helper", 4)], None));
        units.push(mk_unit(4, "dep_bs_helper", UnitKind::Lib, &[], &[], None));
        units.push(mk_unit(1, "build_dep_direct", UnitKind::Lib, &["extra"], &[("build_dep_trans", 2)], None));
        let wg = UnitGraph { units, resolver: Resolver::V2, meta: graph_column(alloc), left_out: graph_column(alloc) };

        let run = |d1: &str, d2: &str, d3_normal: &str, d4_bs: &str| {
            let mut calls = new_lock_scratch(alloc);
            let digest = super::script_deps_digest(&wg, Some(&wg), &lock, UnitId(0), |id| {
                push_lock_id(&mut calls, id, alloc);
                match id {
                    LockId(1) => Some(d1.to_owned()),
                    LockId(2) => Some(d2.to_owned()),
                    LockId(3) => Some(d3_normal.to_owned()),
                    LockId(4) => Some(d4_bs.to_owned()),
                    LockId(_) => None,
                }
            })
            .required("frame ok")
            .required("some digest");
            (digest, calls)
        };

        let (base, calls) = run("dir-v1", "trans-v1", "normal-v1", "helper-v1");
        // Each reachable build-dep LockId must be queried AT MOST ONCE (even though LockId(1) has 2 units!).
        assert_eq!(calls.iter().filter(|&&id| id == LockId(1)).count(), 1, "LockId(1) must be memoized to 1 call");
        assert_eq!(calls.iter().filter(|&&id| id == LockId(2)).count(), 1, "LockId(2) must be queried once");
        assert_eq!(calls.iter().filter(|&&id| id == LockId(4)).count(), 1, "LockId(4) (dep build-script dep) must be queried once");
        // Negative control: normal/dev path dep LockId(3) must NEVER be queried or hashed.
        assert!(!calls.contains(&LockId(3)), "normal/dev path dep must NEVER trigger path_files when wasm_graph is present");
        let (same_after_normal_edit, _) = run("dir-v1", "trans-v1", "normal-v2", "helper-v1");
        assert_eq!(base, same_after_normal_edit, "editing a normal/dev path dep must NOT change script_deps_digest");

        // Positive controls: direct, transitive, and dep-build-script path deps MUST change digest.
        let (changed_direct, _) = run("dir-v2", "trans-v1", "normal-v1", "helper-v1");
        assert_ne!(base, changed_direct, "editing direct path build-dep must change script_deps_digest");
        let (changed_trans, _) = run("dir-v1", "trans-v2", "normal-v1", "helper-v1");
        assert_ne!(base, changed_trans, "editing transitive path build-dep must change script_deps_digest");
        let (changed_helper, _) = run("dir-v1", "trans-v1", "normal-v1", "helper-v2");
        assert_ne!(base, changed_helper, "editing path build-dep of a build-dep's build.rs must change script_deps_digest");

        // Fallback mode (`wasm_graph = None`) must ALSO memoize `path_files` to at most once per LockId
        // even when a package appears in both `lines` and `lock_lines`.
        let mut fallback_calls = new_lock_scratch(alloc);
        let _ = super::script_deps_digest(&wg, None, &lock, UnitId(0), |id| {
            push_lock_id(&mut fallback_calls, id, alloc);
            Some(format!("fb-{}", id.0))
        })
        .required("frame ok");
        for pkg_idx in 0..5u32 {
            assert!(
                fallback_calls.iter().filter(|&&id| id == LockId(pkg_idx)).count() <= 1,
                "fallback mode must call path_files at most once for LockId({pkg_idx})"
            );
        }
    }

    #[test]
    fn script_digest_resolves_qualified_includes_and_static_concat_lexically() {
        let dir = env::temp_dir().join(format!("blaze-script-includes-{}", process::id()));
        fs::create_dir_all(dir.join("src")).required("script folder");
        fs::write(dir.join("Cargo.toml"), "[package]\nname = \"s\"\n").required("manifest");
        fs::write(dir.join("build.rs"), r##"
            ::core::include!(r#"src/helper.rs"#);
            const IGNORED: &str = std::stringify!(include_bytes!(env!("DYNAMIC")));
            const RAW: &[u8] = br#"include!("ignored")"#;
        "##).required("entry");
        fs::write(dir.join("src/helper.rs"), r##"
            const TEXT: &str = core::include_str!(::std::concat!(
                core::env!(r#"CARGO_MANIFEST_DIR"#,), "/absent/../", concat!("msg", ".txt"),));
            const DATA: &[u8] = std::include_bytes![concat!("../", r"blob.bin"),];
        "##).required("helper");
        let digest = || super::script_files_digest(&dir, "build.rs").required("digest");
        let absent = digest();
        let (pin, candidates) = super::script_files_digest_with_reads(&dir, "build.rs").required("include candidates");
        assert_eq!(pin, absent);
        let mut expected = crate::include_reads::ReadSet::default();
        let helper = fs::read(dir.join("src/helper.rs")).required("helper source");
        expected.record(crate::include_reads::Scope::Package, "src/helper.rs", Some(&helper)).required("source");
        for path in ["msg.txt", "blob.bin"] {
            expected.record(crate::include_reads::Scope::Package, path, None).required("absent data");
        }
        assert_eq!(candidates, expected);
        fs::write(dir.join("blob.bin"), [0xffu8]).required("binary");
        let binary = digest();
        expected = crate::include_reads::ReadSet::default();
        expected.record(crate::include_reads::Scope::Package, "src/helper.rs", Some(&helper)).required("source");
        expected.record(crate::include_reads::Scope::Package, "msg.txt", None).required("absent text");
        expected.record(crate::include_reads::Scope::Package, "blob.bin", Some(&[0xff])).required("binary data");
        assert_eq!(super::script_files_digest_with_reads(&dir, "build.rs").required("binary read").1, expected);
        assert_ne!(absent, binary);
        fs::write(dir.join("msg.txt"), "one").required("text");
        let text = digest();
        assert_ne!(binary, text);
        fs::write(dir.join("msg.txt"), "two").required("edit");
        assert_ne!(text, digest());
        fs::remove_file(dir.join("msg.txt")).required("delete");
        assert_eq!(binary, digest());
        fs::write(dir.join("build.rs"), r#"include_bytes!("src");"#).required("directory include");
        super::script_files_digest(&dir, "build.rs").expect_err("directory is not an absent input");
        super::script_files_digest_with_reads(&dir, "build.rs").expect_err("directory is not an absent input");
        for argument in [r#""""#, r#"b"blob.bin""#, r#"br"blob.bin""#, r#""bad\0path""#, r#"concat!("foo", env!("OTHER"))"#] {
            fs::write(dir.join("build.rs"), format!("std::include_bytes!({argument});")).required("bad include");
            let error = super::script_files_digest(&dir, "build.rs").expect_err("invalid path expression");
            assert_eq!(error.kind(), std::io::ErrorKind::InvalidData);
        }
        fs::write(dir.join("build.rs"), r#"include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/../escape"));"#).required("escape");
        let error = super::script_files_digest(&dir, "build.rs").expect_err("outside package");
        assert_eq!(error.kind(), std::io::ErrorKind::PermissionDenied);
        fs::remove_dir_all(dir).required("clean up");
    }

    #[test]
    fn script_digest_follows_declared_modules_only_and_breaks_cycles() {
        let dir = env::temp_dir().join(format!("blaze-script-modules-{}", process::id()));
        for folder in ["helper", "top", "custom/inner", "src"] {
            fs::create_dir_all(dir.join(folder)).required("script folder");
        }
        fs::write(dir.join("Cargo.toml"), "[package]\nname = \"s\"\nbuild = \"entry.rs\"\n").required("manifest");
        fs::write(dir.join("entry.rs"), r##"
            mod /* outer /* nested */ */ helper;
            mod top;
            #[path = "custom/foo.rs"] pub(crate) mod alternate;
            mod choices {
                #[cfg_attr(all(), path = "config.rs")]
                #[cfg_attr(any(), cfg_attr(all(), path = "other.rs"))]
                mod configured;
            }
            include!("src/extra.rs");
            const A: &str = stringify!(#[path = "../x.rs"] mod x;);
            const B: &str = stringify![#[path = "../y.rs"] mod y;];
            const C: &str = stringify!{#[path = "../z.rs"] mod z;};
            // #[path = "src/lib.rs"] mod ignored;
            /* mod src; */
            const TEXT: &str = r#"#[path = "src/lib.rs"] mod ignored;"#;
            fn main() {}
        "##).required("entry");
        fs::write(dir.join("src/extra.rs"), r#"
            fn nested() { println!("{:?}", include_bytes!("data.bin")); }
            const MSG: &str = r#include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/msg.txt"));
        "#).required("include");
        fs::write(dir.join("msg.txt"), "hello").required("message");
        fs::write(dir.join("src/data.bin"), [255u8]).required("binary");
        fs::write(dir.join("helper/mod.rs"), "mod sub;").required("helper");
        fs::write(dir.join("helper/sub.rs"), "#[path = \"../entry.rs\"] mod cycle;").required("cycle");
        fs::write(dir.join("top.rs"), "mod leaf;").required("top");
        fs::write(dir.join("top/leaf.bl"), "").required("leaf");
        fs::write(dir.join("custom/foo.rs"), "mod inner { mod leaf; }").required("custom");
        fs::write(dir.join("custom/inner/leaf.rs"), "").required("inline child");
        fs::create_dir_all(dir.join("choices")).required("conditional folder");
        fs::write(dir.join("choices/config.rs"), "").required("conditional");
        fs::write(dir.join("choices/other.rs"), "").required("nested conditional");
        fs::write(dir.join("choices/configured.rs"), "").required("default");
        fs::write(dir.join("src/lib.rs"), "").required("library");
        let digest = || super::script_files_digest(&dir, "entry.rs").required("digest");
        let mut before = digest();
        fs::write(dir.join("src/lib.rs"), "// unrelated").required("library edit");
        assert_eq!(before, digest());
        fs::write(dir.join("src/data.bin"), [0u8, 255]).required("binary edit");
        let after_binary = digest();
        assert_ne!(before, after_binary);
        before = after_binary;
        for file in [
            "src/extra.rs", "msg.txt", "helper/mod.rs", "helper/sub.rs", "top/leaf.bl", "custom/foo.rs",
            "custom/inner/leaf.rs", "choices/config.rs", "choices/other.rs", "choices/configured.rs",
        ] {
            let path = dir.join(file);
            let source = fs::read_to_string(&path).required("module");
            fs::write(path, format!("{source}\n// edited")).required("module edit");
            let after = digest();
            assert_ne!(before, after, "ignored change to {file}");
            before = after;
        }
        fs::write(dir.join("src/extra.rs"), r#"r#include!(env!("DYNAMIC_PATH"));"#).required("computed include");
        let error = super::script_files_digest(&dir, "entry.rs").expect_err("untracked include");
        assert_eq!(error.kind(), std::io::ErrorKind::InvalidData);
        assert!(error.to_string().contains("src/extra.rs"));
        fs::remove_dir_all(dir).required("clean up");
    }

    #[cfg(unix)]
    #[test]
    fn script_digest_tracks_alias_children_and_identical_link_retargets() {
        use std::os::unix::fs::symlink;

        let dir = env::temp_dir().join(format!("blaze-script-links-{}", process::id()));
        fs::create_dir_all(dir.join("custom")).required("script folder");
        fs::write(dir.join("Cargo.toml"), "[package]\nname = \"s\"\n").required("manifest");
        fs::write(dir.join("build.rs"), r#"#[path = "custom/foo.rs"] mod helper;"#).required("entry");
        for file in ["a.rs", "b.rs"] {
            fs::write(dir.join(file), "mod child;").required("link target");
        }
        let link = dir.join("custom/foo.rs");
        symlink("../a.rs", &link).required("link");
        fs::write(dir.join("custom/child.rs"), "").required("child");
        let digest = || super::script_files_digest(&dir, "build.rs").required("digest");
        let before = digest();
        fs::write(dir.join("custom/child.rs"), "// edited").required("child edit");
        let edited = digest();
        assert_ne!(before, edited);
        super::script_files_digest_with_reads(&dir, "build.rs").required("local module alias");
        fs::write(dir.join("build.rs"), r#"include_bytes!("custom/foo.rs");"#).required("link include");
        super::script_files_digest_with_reads(&dir, "build.rs").expect_err("unverifiable include link");
        fs::write(dir.join("build.rs"), r#"#[path = "custom/foo.rs"] mod helper;"#).required("restore entry");
        fs::remove_file(&link).required("unlink");
        symlink("../b.rs", &link).required("retarget");
        assert_ne!(edited, digest());
        fs::remove_dir_all(dir).required("clean up");
    }

    #[test]
    fn script_digest_rejects_module_escape_even_for_missing_files() {
        let dir = env::temp_dir().join(format!("blaze-script-escape-{}", process::id()));
        fs::create_dir_all(&dir).required("script folder");
        fs::write(dir.join("Cargo.toml"), "[package]\nname = \"s\"\n").required("manifest");
        fs::write(dir.join("build.rs"), r#"#[path = "../outside.rs"] mod helper;"#).required("entry");
        let error = super::script_files_digest(&dir, "build.rs").expect_err("outside package");
        assert_eq!(error.kind(), std::io::ErrorKind::PermissionDenied);
        fs::remove_dir_all(dir).required("clean up");
    }

    #[test]
    fn streaming_script_files_digest_matches_exact_wire_format() {
        let alloc = blaze_own::testing::heap().alloc();
        let dir = env::temp_dir().join(format!("blaze-script-files-streaming-test-{}", process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(dir.join("build")).required("mkdir build");
        fs::create_dir_all(dir.join("src")).required("mkdir src");
        fs::write(dir.join("Cargo.toml"), b"[package]\nname = \"s\"\n").required("Cargo.toml");
        fs::write(dir.join("build/main.rs"), b"mod helper; fn main() {}\n").required("build/main.rs");
        fs::write(dir.join("build/helper.rs"), b"pub fn h() {}\n").required("build/helper.rs");
        fs::create_dir_all(dir.join("build/.git")).required("mkdir .git");
        fs::write(dir.join("build/.git/ignored.rs"), b"ignored").required("VCS metadata");
        fs::write(dir.join("top.rs"), b"// top\n").required("top.rs");
        fs::write(dir.join("src/lib.rs"), b"// ignored by script_files_digest\n").required("src/lib.rs");

        let mut entries = [
            ("Cargo.toml", &b"[package]\nname = \"s\"\n"[..]),
            ("build/helper.rs", &b"pub fn h() {}\n"[..]),
            ("build/main.rs", &b"mod helper; fn main() {}\n"[..]),
            ("top.rs", &b"// top\n"[..]),
        ];
        entries.sort_by(|a, b| a.0.as_bytes().cmp(b.0.as_bytes()));
        let wire = with alloc = alloc {
            let mut wire = crate::guarded::Scratch::new();
            for (p, b) in &entries {
                wire.extend_from_slice(p.as_bytes());
                wire.push(0);
                wire.extend_from_slice(&u64::try_from(b.len()).required("file length").to_le_bytes());
                wire.extend_from_slice(b);
            }
            wire
        };
        let oracle = crate::module::sha256_hex(wire.as_slice());
        assert_eq!(super::script_files_digest(&dir, "./build/main.rs").required("digest"), oracle);
        assert_eq!(super::script_files_digest(&dir, "missing.rs").expect_err("required script").kind(), std::io::ErrorKind::NotFound);

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn script_deps_digest_rejects_mismatched_wasm_side_or_features_and_falls_back() {
        use blaze_manifest::lock::{Lock, LockId};
        use blaze_unit_graph::{Resolver, Text, Unit, UnitDep, UnitGraph, UnitKind};
        let alloc = blaze_own::testing::heap().alloc();

        let mk_lock = |reg_sum: &str| {
            format!(
                "version = 4\n\n\
                 [[package]]\nname = \"app\"\nversion = \"0.1.0\"\ndependencies = [\"host_dep\", \"reg_dep\", \"wasi_only_path\"]\n\n\
                 [[package]]\nname = \"host_dep\"\nversion = \"0.1.0\"\n\n\
                 [[package]]\nname = \"reg_dep\"\nversion = \"0.1.0\"\nsource = \"registry+https://github.com/rust-lang/crates.io-index\"\nchecksum = \"{reg_sum}\"\n\n\
                 [[package]]\nname = \"wasi_only_path\"\nversion = \"0.1.0\"\n"
            )
        };
        let lock_a_txt = mk_lock("1111111111111111111111111111111111111111111111111111111111111111");
        let lock_b_txt = mk_lock("2222222222222222222222222222222222222222222222222222222222222222");
        let lock_a = Lock::read(lock_a_txt.as_bytes(), alloc).required("lock_a");
        let lock_b = Lock::read(lock_b_txt.as_bytes(), alloc).required("lock_b");

        let mk_unit = |pkg: u32, name: &str, kind: UnitKind<'static>, for_host: bool, feature_side: blaze_unit_graph::HostFeatureSide, feats: &[&str], deps: &[(&str, u32)], bs: Option<u32>| {
            let mut d = graph_column(alloc);
            for &(dn, du) in deps {
                d.push(UnitDep { name: Text::from_str_in(dn, alloc), unit: UnitId(du) });
            }
            let mut f = graph_column(alloc);
            for &feat in feats {
                f.push(Text::from_str_in(feat, alloc));
            }
            let root = if kind == UnitKind::BuildScript { "build.rs" } else { "src/lib.rs" };
            Unit {
                package: LockId(pkg),
                name: Text::from_str_in(name, alloc),
                version: Text::from_str_in("0.1.0", alloc),
                kind,
                for_host,
                feature_side,
                edition: edition::PackageEdition::of_manifest("2021").required("2021"),
                crate_name: Text::from_str_in(name, alloc),
                root: Text::from_str_in(root, alloc),
                features: f,
                cfg: graph_column(alloc),
                deps: d,
                build_script: bs.map(UnitId),
                links: None,
            }
        };

        use blaze_unit_graph::HostFeatureSide;
        // Host graph: target-side `app` BuildScript (features=["want"]) -> `host_dep` (path).
        let mut host_units = graph_column(alloc);
        host_units.push(mk_unit(0, "app", UnitKind::BuildScript, true, HostFeatureSide::Target, &["want"], &[("host_dep", 1)], None));
        host_units.push(mk_unit(1, "host_dep", UnitKind::Lib, true, HostFeatureSide::Host, &[], &[], None));
        host_units.push(mk_unit(0, "app", UnitKind::Lib, false, HostFeatureSide::Target, &["want"], &[], Some(0)));
        let host_graph = UnitGraph { units: host_units, resolver: Resolver::V2, meta: graph_column(alloc), left_out: graph_column(alloc) };

        // Case 1: wasm_graph only has `app` BuildScript with WRONG features (`["other"]`) and empty deps.
        let mut wg_feats_units = graph_column(alloc);
        wg_feats_units.push(mk_unit(0, "app", UnitKind::BuildScript, true, HostFeatureSide::Target, &["other"], &[], None));
        wg_feats_units.push(mk_unit(0, "app", UnitKind::Lib, false, HostFeatureSide::Target, &["other"], &[], Some(0)));
        let wg_wrong_feats = UnitGraph { units: wg_feats_units, resolver: Resolver::V2, meta: graph_column(alloc), left_out: graph_column(alloc) };

        // Case 2: wasm_graph only has `app` BuildScript with WRONG HostFeatureSide (host-side) and empty deps.
        let mut wg_side_units = graph_column(alloc);
        wg_side_units.push(mk_unit(0, "app", UnitKind::BuildScript, true, HostFeatureSide::Host, &["want"], &[], None));
        wg_side_units.push(mk_unit(0, "app", UnitKind::Lib, true, HostFeatureSide::Host, &["want"], &[], Some(0)));
        let wg_wrong_side = UnitGraph { units: wg_side_units, resolver: Resolver::V2, meta: graph_column(alloc), left_out: graph_column(alloc) };

        let fallback_v1 = super::script_deps_digest(&host_graph, None, &lock_a, UnitId(0), |id| (id == LockId(1)).then(|| "h-v1".to_owned()))
            .required("ok")
            .required("fallback digest");
        let fallback_v2 = super::script_deps_digest(&host_graph, None, &lock_a, UnitId(0), |id| (id == LockId(1)).then(|| "h-v2".to_owned()))
            .required("ok")
            .required("fallback digest v2");
        assert_ne!(fallback_v1, fallback_v2);

        for (label, wg) in [("wrong features", &wg_wrong_feats), ("wrong side", &wg_wrong_side)] {
            let run_wg = |lock: &Lock<'_>, host_hex: &str, wasi_hex: &str| {
                super::script_deps_digest(&host_graph, Some(wg), lock, UnitId(0), |id| match id {
                    LockId(1) => Some(host_hex.to_owned()),
                    LockId(3) => Some(wasi_hex.to_owned()),
                    LockId(_) => None,
                })
                .required("ok")
                .required("mismatched wasm root must not return None")
            };
            let d1 = run_wg(&lock_a, "h-v1", "w-v1");
            let d_host_edit = run_wg(&lock_a, "h-v2", "w-v1");
            let d_wasi_path_edit = run_wg(&lock_a, "h-v1", "w-v2");
            let d_lock_b = run_wg(&lock_b, "h-v1", "w-v1");
            assert_ne!(d1, d_host_edit, "{label}: must still cover host path build-dep");
            assert_ne!(d1, d_wasi_path_edit, "{label}: must pin WASI-only lock path build-dep by its actual contents");
            assert_ne!(d1, d_lock_b, "{label}: must still cover lock-pinned dep in fallback mode");
        }

        // Case 3 (Wave 14 PR 3 positive control): host-side `app` BuildScript in host_graph matches
        // an orphan (`saw_server == false`) host-side `app` BuildScript in wasm_graph with zero
        // deps, returning `Ok(None)` instead of falling back to the lock walk.
        let mut host_side_units = graph_column(alloc);
        host_side_units.push(mk_unit(0, "app", UnitKind::BuildScript, true, HostFeatureSide::Host, &["want"], &[("host_dep", 1)], None));
        host_side_units.push(mk_unit(1, "host_dep", UnitKind::Lib, true, HostFeatureSide::Host, &[], &[], None));
        host_side_units.push(mk_unit(0, "app", UnitKind::Lib, true, HostFeatureSide::Host, &["want"], &[], Some(0)));
        let host_side_graph = UnitGraph { units: host_side_units, resolver: Resolver::V2, meta: graph_column(alloc), left_out: graph_column(alloc) };

        let mut wg_orphan_host_units = graph_column(alloc);
        wg_orphan_host_units.push(mk_unit(0, "app", UnitKind::BuildScript, true, HostFeatureSide::Host, &["want"], &[], None));
        let wg_orphan_host = UnitGraph { units: wg_orphan_host_units, resolver: Resolver::V2, meta: graph_column(alloc), left_out: graph_column(alloc) };

        assert_eq!(
            super::script_deps_digest(&host_side_graph, Some(&wg_orphan_host), &lock_a, UnitId(0), |_| None).required("ok"),
            None,
            "orphan Host-side BuildScript in wasm_graph must match Host-side root instead of falling back"
        );

        // Case 4 (libc 0.2.191 / rustix regression): WASI-only target dep adds `extra_traits` to
        // Host-side `app` BuildScript (`["default", "std"]` -> `["default", "extra_traits", "std"]`).
        // Must match wasm_graph without falling back to Cargo.lock, AND must return a distinct
        // `Some(digest)` covering the WASI-added root features (Rule 21).
        let mut host_libc_units = graph_column(alloc);
        host_libc_units.push(mk_unit(0, "app", UnitKind::BuildScript, true, HostFeatureSide::Host, &["default", "std"], &[], None));
        host_libc_units.push(mk_unit(0, "app", UnitKind::Lib, true, HostFeatureSide::Host, &["default", "std"], &[], Some(0)));
        let host_libc_graph = UnitGraph { units: host_libc_units, resolver: Resolver::V2, meta: graph_column(alloc), left_out: graph_column(alloc) };

        let mut wg_sup_a_units = graph_column(alloc);
        wg_sup_a_units.push(mk_unit(0, "app", UnitKind::BuildScript, true, HostFeatureSide::Host, &["default", "extra_traits", "std"], &[], None));
        let wg_sup_a = UnitGraph { units: wg_sup_a_units, resolver: Resolver::V2, meta: graph_column(alloc), left_out: graph_column(alloc) };

        let mut wg_sup_b_units = graph_column(alloc);
        wg_sup_b_units.push(mk_unit(0, "app", UnitKind::BuildScript, true, HostFeatureSide::Host, &["default", "extra_other", "std"], &[], None));
        let wg_sup_b = UnitGraph { units: wg_sup_b_units, resolver: Resolver::V2, meta: graph_column(alloc), left_out: graph_column(alloc) };

        let d_sup_a = super::script_deps_digest(&host_libc_graph, Some(&wg_sup_a), &lock_a, UnitId(0), |id| {
            panic!("matched superset wasm root with zero build-deps must not fall back to lock path dep {id:?}")
        })
        .required("ok")
        .required("WASI-added root features must produce Some(digest) for Rule 21");
        let d_sup_b = super::script_deps_digest(&host_libc_graph, Some(&wg_sup_b), &lock_a, UnitId(0), |id| {
            panic!("matched superset wasm root with zero build-deps must not fall back to lock path dep {id:?}")
        })
        .required("ok")
        .required("second WASI-added root feature set must produce Some(digest)");
        assert_ne!(d_sup_a, d_sup_b, "distinct WASI-added root features must produce distinct deps digests");

        // Negative controls for superset matching:
        // - Wrong HostFeatureSide (Target vs Host) still falls back (reads lock).
        // - Missing requested feature (`["default", "missing", "std"]` vs `["default", "extra_traits", "std"]`) falls back.
        // - Ambiguous superset (two distinct superset units on the same side) falls back.
        let mut host_target_libc_units = graph_column(alloc);
        host_target_libc_units.push(mk_unit(0, "app", UnitKind::BuildScript, true, HostFeatureSide::Target, &["default", "std"], &[], None));
        let host_target_libc = UnitGraph { units: host_target_libc_units, resolver: Resolver::V2, meta: graph_column(alloc), left_out: graph_column(alloc) };

        let mut host_missing_libc_units = graph_column(alloc);
        host_missing_libc_units.push(mk_unit(0, "app", UnitKind::BuildScript, true, HostFeatureSide::Host, &["default", "missing", "std"], &[], None));
        let host_missing_libc = UnitGraph { units: host_missing_libc_units, resolver: Resolver::V2, meta: graph_column(alloc), left_out: graph_column(alloc) };

        let mut wg_ambig_units = graph_column(alloc);
        wg_ambig_units.push(mk_unit(0, "app", UnitKind::BuildScript, true, HostFeatureSide::Host, &["default", "extra_a", "std"], &[], None));
        wg_ambig_units.push(mk_unit(0, "app", UnitKind::BuildScript, true, HostFeatureSide::Host, &["default", "extra_b", "std"], &[], None));
        let wg_ambig = UnitGraph { units: wg_ambig_units, resolver: Resolver::V2, meta: graph_column(alloc), left_out: graph_column(alloc) };

        let lock_pin = |id| match id {
            LockId(1) => Some("h-v1".to_owned()),
            LockId(3) => Some("w-v1".to_owned()),
            LockId(_) => None,
        };
        for (label, hg, wg) in [
            ("wrong side superset", &host_target_libc, &wg_sup_a),
            ("missing requested feature", &host_missing_libc, &wg_sup_a),
            ("ambiguous supersets", &host_libc_graph, &wg_ambig),
        ] {
            let d_lock_a = super::script_deps_digest(hg, Some(wg), &lock_a, UnitId(0), lock_pin)
                .required("ok")
                .required("fallback must return Some");
            let d_lock_b = super::script_deps_digest(hg, Some(wg), &lock_b, UnitId(0), lock_pin)
                .required("ok")
                .required("fallback must return Some for lock_b");
            assert_ne!(d_lock_a, d_lock_b, "{label}: must fall back to lock walk instead of matching invalid wasm root");
        }
    }
}
