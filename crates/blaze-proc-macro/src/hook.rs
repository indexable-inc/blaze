//! The proc-macro hook of the expansion pipeline: what an [`blaze_expand::ExpandCx`]'s
//! `run_proc_macro` calls, so a derive, attribute or function-like proc macro met while a crate
//! is expanded is run (or found in its record) and blaze-expand checks and places its output.
//!
//! - [`ProcMacros`] holds, for one build, the macro crates a caller registered
//!   ([`ProcMacros::add_crate`]), each with its module record or why it has none, and the
//!   runtime and record store every worker shares. A module is compiled or loaded from its
//!   compiled record once per runtime ([`Runtime::load`]): ahead, by [`ProcMacros::load_all`]
//!   before expansions start, so no call waits on a compile.
//! - [`ProcMacros::run`] is one call: the base key from text, a lookup, and on a miss a run in
//!   the module's sandbox under [`Limits`] and the record kept. Its error is blaze-expand's
//!   [`HostError`]; what it was about is kept as a [`Finding`] naming the macro and the call's
//!   base key, which the caller turns into a finding at the call's place.
//! - A crate with no module is ONE finding, [`Finding::MissingModule`], naming the crate and
//!   its version, however many calls meet it; each call is refused.
//! - A macro's panic and its own diagnostics are in its output ([`Produced::diagnostics`]):
//!   blaze-expand makes them the expansion's diagnostics on the call.
//!
//! Fetching or building a module is not this: a module the store lacks stays missing.

#![expect(
    clippy::disallowed_types,
    reason = "a std Mutex holds the findings across the expansion's threads; blaze_core::lock is not a dependency of this crate"
)]

use std::{
    fs,
    path::{Component, Path},
    sync::{
        Arc, Mutex,
        atomic::{AtomicBool, AtomicU64, Ordering},
    },
};

use blaze_expand::{
    Edition, ExpandCx, HostAsk, HostError, HostWhy, IncludeAs, Included, MacroDefinition, MacroKind, Place, PlaceOf, ProcCall, ProcKind,
    Produced, TokenStream,
};
use blaze_id::{ContentId, CrateItemKey};
use blaze_own::Alloc;
use bstd::sync::PublishOnce;

use crate::{
    host::{CallError, CompiledFinding, ExpandError, Limits, Loaded, Runtime, RuntimeError},
    module::{Exported, ModuleError, ModuleRecord},
    parts::Part,
    record::{
        DirStore, RecordError, base_key,
        table::{self, CrateResults, Kept, Verdicts},
    },
    sandbox::Package,
};

/// A macro crate a build reaches, as its unit names it: what its module is keyed by, but the
/// lock closure, which [`ProcMacros::add_reached`] reads.
#[derive(Clone, Copy, Debug)]
pub struct Reached<'c> {
    pub name: &'c str,
    pub version: &'c str,
    /// `Registry { checksum }` from the lock; `Git { commit, path }`; for a workspace or path
    /// crate `Path { files_sha256 }`, [`crate::module::files_digest`] of
    /// [`crate::module::package_files`] of its folder as it is now.
    pub source: crate::module::Source<'c>,
    /// The host features the unit graph unified it to.
    pub features: &'c [&'c str],
}

/// A macro crate [`ProcMacros::add_reached`] could not register.
#[derive(Debug)]
pub struct AddError {
    pub name: String,
    pub version: String,
    pub why: AddWhy,
}

#[derive(Debug)]
pub enum AddWhy {
    /// Its dependency closure is not in the lock.
    Closure(crate::module::ClosureError),
    /// Its module is in the store but cannot be read.
    Module(ModuleError),
}

impl std::fmt::Display for AddError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match &self.why {
            AddWhy::Closure(e) => write!(f, "macro crate {} {}: its dependency closure: {e:?}", self.name, self.version),
            AddWhy::Module(e) => write!(f, "macro crate {} {}: {e}", self.name, self.version),
        }
    }
}

impl std::error::Error for AddError {}

/// The key a macro crate's definitions name it by: its module identity's key, hashed into the
/// expander's crate key, so the same crate at the same identity is one crate everywhere.
pub fn crate_key(module_key: &str) -> CrateItemKey {
    CrateItemKey(ContentId::of("blaze proc-macro crate", module_key.as_bytes()))
}

/// What a call's run found, for the caller to report at the call's place.
#[derive(Debug)]
pub enum Finding {
    /// The macro crate has no module: reported once per crate.
    MissingModule { name: String, version: String, why: String },
    /// The module did not compile or load: reported once per crate.
    Unloadable { krate: String, error: RuntimeError },
    /// A compiled record was not loaded (removed, and its module compiled again).
    Compiled(CompiledFinding),
    /// The call named a crate the caller did not register.
    UnknownCrate { krate: CrateItemKey },
    /// The module exports no macro of that name and kind.
    NoSuchMacro { krate: String, name: String, kind: ProcKind },
    /// The run stopped: a limit, a refusal or a failure, naming the macro.
    Call { base: ContentId, error: ExpandError },
    /// The expansion ran but its record could not be read or kept.
    Record { base: ContentId, error: RecordError },
    /// The comptime patch accepted the call's input and then did not finish: a bug in the
    /// patch; the call failed and the real macro was not run (rule 3).
    PatchBug(crate::comptime_patch::PatchBug),
}

impl std::fmt::Display for Finding {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Finding::MissingModule { why, .. } => write!(f, "{why}"),
            Finding::Unloadable { krate, error } => write!(f, "the proc-macro module of {krate} does not load: {error}"),
            Finding::Compiled(finding) => write!(f, "{finding}"),
            Finding::UnknownCrate { krate } => write!(f, "a proc macro of the crate {:x}, which this build did not register", krate.0),
            Finding::NoSuchMacro { krate, name, kind } => write!(f, "{krate} exports no {kind:?} macro `{name}`"),
            Finding::Call { base, error } => write!(f, "{error} (call {base:x})"),
            Finding::Record { base, error } => write!(f, "{error} (call {base:x})"),
            Finding::PatchBug(bug) => write!(f, "{bug}"),
        }
    }
}

/// One registered macro crate.
struct MacroCrate {
    key: CrateItemKey,
    /// `name version`.
    label: String,
    module: Result<ModuleRecord, ModuleError>,
    /// Module store root (`<home>/.blaze/v2`) for late-published modules compiled on demand by a
    /// `MacroModule` task after `ProcRunner` was initialized.
    module_store: Option<std::path::PathBuf>,
    /// Populated once when an initially-`Missing` module is published to `module_store` later in
    /// the same command.
    published: PublishOnce<ModuleRecord>,
    /// Whether its missing or unloadable module was reported.
    reported: AtomicBool,
    /// Its module as the runtime loaded it, for the command: asked of the runtime once (its
    /// compiled record found by the wasm's digest and the engine's settings), then one read
    /// of this cell a call. Empty while no call has loaded it, and after a load that failed
    /// (the runtime keeps the failure: the next call is told it again).
    loaded: PublishOnce<Arc<Loaded>>,
}

impl MacroCrate {
    /// Returns the module record, checking `module_store` once if the module was initially missing
    /// (e.g. self-compiled on demand by a `MacroModule` task that completed after `ProcRunner`
    /// started).
    fn resolve_module(&self) -> Result<&ModuleRecord, &ModuleError> {
        match &self.module {
            Ok(module) => Ok(module),
            Err(error) => {
                if let Some(module) = self.published.get() {
                    return Ok(module);
                }
                if let (Some(store), ModuleError::Missing { name, version, key }) = (&self.module_store, error)
                    && let Ok(record) = crate::module::read_module_by_key(store, key.clone(), name, version)
                {
                    drop(self.published.set(record));
                    if let Some(module) = self.published.get() {
                        return Ok(module);
                    }
                }
                Err(error)
            }
        }
    }

    /// See [`MacroCrate::loaded`].
    fn loaded(&self, runtime: &Runtime, module: &ModuleRecord) -> Result<Arc<Loaded>, RuntimeError> {
        if let Some(loaded) = self.loaded.get() {
            // clone: the handle, a refcount.
            return Ok(Arc::clone(loaded));
        }
        let loaded = runtime.load(module)?;
        // clone: the handle, a refcount. A worker that published first published the same
        // handle (the runtime loads a module once), so the one given back is dropped.
        drop(self.loaded.set(Arc::clone(&loaded)));
        Ok(loaded)
    }
}

/// The hook: see the module's doc.
pub struct ProcMacros<'r> {
    runtime: &'r Runtime,
    store: &'r DirStore,
    limits: Limits,
    crates: Vec<MacroCrate>,
    findings: Mutex<Vec<Finding>>,
    /// Warm pool of native `rust-analyzer-proc-macro-srv` workers for zero-Wasm `.dylib`/`.so`
    /// proc-macro modules (D175 fast path; spawned lazily only when a native module runs).
    native_pool: Arc<crate::native_bridge::NativeServerPool>,
    /// Whether the built-in comptime patch library (`crate::comptime_patch`: `serde_derive`,
    /// `bytemuck_derive`, `thiserror-impl`, `derive_more`, `strum_macros`, `paste`) is enabled.
    /// Enabled by default; disable with `BLAZE_NO_COMPTIME_PATCH=1` or [`Self::set_comptime_patch`].
    comptime_patch_enabled: bool,
    /// Calls of patched macros by the route the patch's predicate chose
    /// ([`crate::comptime_patch::ComptimePatchStats`]).
    patch_hits: AtomicU64,
    patch_declined: AtomicU64,
    patch_bugs: AtomicU64,
    stage_seq: AtomicU64,
    /// Each package a call was expanded in, with its crate name's results and its own
    /// verdicts on them: sorted by the package's address, which a slot keeps alive, so a
    /// package is found by identity with no hash of it a call.
    /// DEBT: prelude `Vec`s here and in the table's rows, not blaze-own's with an allocator
    /// passed: `ProcMacros::new` takes none (its callers are other lanes' drivers).
    slots: Mutex<Vec<Arc<CrateSlot>>>,
    /// Each crate name's results as this command found them, with the rows it ran
    /// ([`crate::record::table`]): sorted by the name, one for every package of that name
    /// (two packages with a table each would each write it, the second without the first's
    /// rows).
    tables: Mutex<Vec<Arc<CrateResults>>>,
}

/// One package's results: see [`ProcMacros::slots`].
struct CrateSlot {
    package: Arc<Package>,
    results: Arc<CrateResults>,
    /// This package's verdict on each read list of `results`' table.
    verdicts: Verdicts,
}

/// What [`ProcMacros::keep_all`] wrote.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct KeptAll {
    /// Crates whose table was written again.
    pub tables: usize,
    /// The rows those tables hold, and their bytes with the seals.
    pub rows: usize,
    pub bytes: usize,
}

impl<'r> ProcMacros<'r> {
    pub fn new(runtime: &'r Runtime, store: &'r DirStore, limits: Limits) -> ProcMacros<'r> {
        let comptime_patch_enabled = std::env::var_os("BLAZE_NO_COMPTIME_PATCH").is_none();
        ProcMacros {
            runtime,
            store,
            limits,
            crates: Vec::new(),
            findings: Mutex::new(Vec::new()),
            native_pool: Arc::new(crate::native_bridge::NativeServerPool::new()),
            comptime_patch_enabled,
            patch_hits: AtomicU64::new(0),
            patch_declined: AtomicU64::new(0),
            patch_bugs: AtomicU64::new(0),
            stage_seq: AtomicU64::new(0),
            slots: Mutex::new(Vec::new()),
            tables: Mutex::new(Vec::new()),
        }
    }

    /// Enable or disable Blaze's default built-in comptime patch library (`serde_derive`,
    /// `bytemuck_derive`, `thiserror-impl`, `derive_more`, `strum_macros`, `paste`).
    pub fn set_comptime_patch(&mut self, enabled: bool) {
        self.comptime_patch_enabled = enabled;
    }

    /// Whether the built-in comptime patch library is enabled on this hook.
    pub fn comptime_patch_enabled(&self) -> bool {
        self.comptime_patch_enabled
    }

    /// Calls of patched macros by the route the patch's predicate chose.
    pub fn comptime_patch_stats(&self) -> crate::comptime_patch::ComptimePatchStats {
        crate::comptime_patch::ComptimePatchStats {
            hits: self.patch_hits.load(Ordering::Relaxed),
            declined: self.patch_declined.load(Ordering::Relaxed),
            bugs: self.patch_bugs.load(Ordering::Relaxed),
        }
    }

    /// The results filed under the crate name `krate`: opened at the name's first call (one
    /// read of its table, proved once), shared after.
    fn results(&self, krate: blaze_ids::ContentId) -> Result<Arc<CrateResults>, RecordError> {
        let held = |tables: &Vec<Arc<CrateResults>>| {
            let at = tables.partition_point(|it| it.krate().0 < krate.0);
            // clone: the table, a refcount.
            (at, tables.get(at).filter(|it| it.krate() == krate).map(Arc::clone))
        };
        if let (_, Some(results)) = held(&crate::host::lock(&self.tables)) {
            return Ok(results);
        }
        // Opened outside the lock: another worker's calls do not wait on this crate's read.
        let made = Arc::new(table::open(self.store, krate, self.runtime.heap().shared())?);
        let mut tables = crate::host::lock(&self.tables);
        match held(&tables) {
            // Another worker opened it meanwhile: its table is the name's, this one is dropped.
            (_, Some(results)) => Ok(results),
            (at, None) => {
                // clone: the table, a refcount.
                tables.insert(at, Arc::clone(&made));
                Ok(made)
            }
        }
    }

    /// The results of the crate `package` is: opened at the package's first call (one read
    /// of the crate's table, proved once), found by the package's identity after.
    fn slot(&self, package: &Arc<Package>) -> Result<Arc<CrateSlot>, RecordError> {
        let address = |slot: &Arc<CrateSlot>| Arc::as_ptr(&slot.package).addr();
        let wanted = Arc::as_ptr(package).addr();
        {
            let slots = crate::host::lock(&self.slots);
            let at = slots.partition_point(|slot| address(slot) < wanted);
            if let Some(slot) = slots.get(at).filter(|slot| address(slot) == wanted) {
                // clone: the slot, a refcount.
                return Ok(Arc::clone(slot));
            }
        }
        let results = self.results(table::crate_name(package))?;
        let verdicts = Verdicts::of(&results);
        // clone: the package, a refcount the slot holds so its address stays this package's.
        let made = Arc::new(CrateSlot { package: Arc::clone(package), results, verdicts });
        let mut slots = crate::host::lock(&self.slots);
        let at = slots.partition_point(|slot| address(slot) < wanted);
        if let Some(slot) = slots.get(at).filter(|slot| address(slot) == wanted) {
            // Another worker opened it meanwhile: its slot is the crate's, this one is dropped.
            return Ok(Arc::clone(slot));
        }
        slots.insert(at, Arc::clone(&made));
        Ok(made)
    }

    /// Writes the results table of every crate this command ran a new call in: each whole,
    /// under a temporary name, renamed onto the crate's. A driver calls it when its crates
    /// are expanded (and may again: a crate with nothing new since is not written).
    pub fn keep_all(&self) -> Result<KeptAll, RecordError> {
        let mut mark = self.runtime.parts().start();
        // clone: the slots and tables, a refcount each: no table is written under a lock.
        use crate::ShareArc;
        let (slots, tables): (Vec<_>, Vec<_>) = (crate::host::lock(&self.slots).iter().map(ShareArc::share_arc).collect(), crate::host::lock(&self.tables).iter().map(ShareArc::share_arc).collect());
        let mut kept = KeptAll::default();
        for results in &tables {
            let verdicts: Vec<&Verdicts> = slots.iter().filter(|slot| Arc::ptr_eq(&slot.results, results)).map(|slot| &slot.verdicts).collect();
            if let Kept::Written { rows, bytes } = results.keep(self.store, &verdicts)? {
                kept.tables += 1;
                kept.rows += rows;
                kept.bytes += bytes;
            }
        }
        mark.lap(Part::Keep);
        Ok(kept)
    }

    /// Registers a macro crate `name version` with its module (as [`crate::module::read_module`]
    /// gave it) under `key`, the crate key its definitions carry. A crate with no module is
    /// registered all the same: its calls are refused, and it is reported once.
    pub fn add_crate(&mut self, key: CrateItemKey, name: &str, version: &str, module: Result<ModuleRecord, ModuleError>) {
        self.add_crate_in(None, key, name, version, module);
    }

    /// Registers a macro crate backed by `store` so that if its module is initially `Missing`
    /// (because a `MacroModule` task is still self-compiling it on demand in the same command),
    /// the first consumer call after `MacroModule` finishes picks up the published module cleanly.
    pub fn add_crate_from_store(&mut self, store: &Path, key: CrateItemKey, name: &str, version: &str, module: Result<ModuleRecord, ModuleError>) {
        self.add_crate_in(Some(store.to_path_buf()), key, name, version, module);
    }

    fn add_crate_in(&mut self, module_store: Option<std::path::PathBuf>, key: CrateItemKey, name: &str, version: &str, module: Result<ModuleRecord, ModuleError>) {
        self.crates.push(MacroCrate {
            key,
            label: format!("{name} {version}"),
            module,
            module_store,
            published: PublishOnce::new(),
            reported: AtomicBool::new(false),
            loaded: PublishOnce::new(),
        });
    }

    /// Registers the macro crate `reached` names, its module read from `store` (the module
    /// store's root: `proc-macro/modules/<key>` under it) by the identity the bootstrap builder
    /// keys it by: its source, its dependency closure in `locked` (the workspace's `Cargo.lock`,
    /// read once) and its host features. Gives the crate key its definitions must carry. A
    /// missing module is registered all the same (one finding at its first call); a crate the
    /// lock does not hold, or a module that cannot be read, is an error naming it.
    pub fn add_reached(&mut self, store: &std::path::Path, locked: &crate::module::LockedPackages<'_, '_>, reached: &Reached<'_>) -> Result<CrateItemKey, AddError> {
        let named = |why| AddError { name: reached.name.to_owned(), version: reached.version.to_owned(), why };
        let deps = locked.closure(reached.name, reached.version).map_err(|e| named(AddWhy::Closure(e)))?;
        let id = crate::module::CrateId { name: reached.name, version: reached.version, source: reached.source, deps: &deps, features: reached.features };
        let key = crate_key(&crate::module::module_key(&id));
        match crate::module::read_module(store, &id) {
            Err(e) if !matches!(e, ModuleError::Missing { .. }) => Err(named(AddWhy::Module(e))),
            module => {
                self.add_crate_from_store(store, key, reached.name, reached.version, module);
                Ok(key)
            }
        }
    }

    /// The macros `key`'s module exports; none when it has no module.
    pub fn exports(&self, key: CrateItemKey) -> &[Exported] {
        match self.crates.iter().find(|it| it.key == key).map(MacroCrate::resolve_module) {
            Some(Ok(module)) => &module.macros,
            _ => &[],
        }
    }

    /// Each registered crate: its key, `name version`, and whether it has a module.
    pub fn crates(&self) -> impl Iterator<Item = (CrateItemKey, &str, bool)> {
        self.crates.iter().map(|it| (it.key, it.label.as_str(), it.resolve_module().is_ok()))
    }

    /// The findings so far, taken, with the compiled records the runtime refused.
    pub fn take_findings(&self) -> Vec<Finding> {
        let mut findings = std::mem::take(&mut *self.findings.lock().unwrap_or_else(std::sync::PoisonError::into_inner));
        findings.extend(self.runtime.take_findings().into_iter().map(Finding::Compiled));
        findings
    }

    /// Every registered crate's module loaded on `workers` threads before any expansion
    /// starts ([`Runtime::load_all`]), so no call waits on a compile. A module that does not
    /// load is reported once, as its first call would. Gives how many modules were compiled
    /// (the rest came from their compiled records).
    pub fn load_all(&self, workers: usize) -> Result<u64, RuntimeError> {
        // Skip native `.dylib` modules — they expand directly via `NativeServerPool` (zero Wasmtime!).
        let modules: Vec<&ModuleRecord> = self
            .crates
            .iter()
            .filter_map(|it| it.module.as_ref().ok())
            .filter(|m| m.native_dylib.is_none())
            .collect();
        if modules.is_empty() {
            return Ok(0);
        }
        let before = self.runtime.compiles();
        let with = self.crates.iter().filter(|it| it.module.as_ref().is_ok_and(|m| m.native_dylib.is_none()));
        for (macro_crate, loaded) in with.zip(self.runtime.load_all(&modules, workers)?) {
            if let Err(error) = loaded
                && !macro_crate.reported.swap(true, Ordering::Relaxed)
            {
                self.report(Finding::Unloadable { krate: macro_crate.label.clone(), error });
            }
        }
        Ok(self.runtime.compiles() - before)
    }

    /// What the runtime's module loads came to so far: the profile's `macro modules` line
    /// ([`crate::host::ModuleLoads`]).
    pub fn module_loads(&self) -> crate::host::ModuleLoads {
        self.runtime.module_loads()
    }

    /// Where the calls' time went so far ([`crate::parts`]).
    pub fn parts(&self) -> &crate::parts::Parts {
        self.runtime.parts()
    }

    fn report(&self, finding: Finding) {
        self.findings.lock().unwrap_or_else(std::sync::PoisonError::into_inner).push(finding);
    }

    /// The native route refused a call before the server ran: reported as the call's finding,
    /// naming the macro crate, the macro and (in `why`) the route and what stopped it.
    fn native_refused(&self, macro_crate: &MacroCrate, export: &Exported, base: ContentId, why: String) -> RunRefused {
        let error = ExpandError {
            krate: macro_crate.label.clone(),
            name: export.name.clone(),
            error: CallError::Failed(format!("native route: {why}")),
        };
        let refused = RunRefused { host: error.error.host_error(), call: Some(error.error.clone()) };
        self.report(Finding::Call { base, error });
        refused
    }

    /// A call of a patched macro, routed once by the patch's predicate and counted by route:
    /// `Some`, the patch's expansion; `None`, declined (the real macro's call, which the
    /// caller runs); `Err`, the patch accepted and failed: a bug, reported, the call failed,
    /// the real macro never run after it.
    fn patch_route<'a>(&self, macro_crate: &MacroCrate, kind: ProcKind, name: &str, call: &ProcCall<'_>, edition: Edition, alloc: Alloc<'a>) -> Result<Option<Produced<'a>>, RunRefused> {
        match crate::comptime_patch::route(&macro_crate.label, kind, name, call, edition, alloc) {
            Ok(crate::comptime_patch::Route::Patch(produced)) => {
                self.patch_hits.fetch_add(1, Ordering::Relaxed);
                Ok(Some(produced))
            }
            Ok(crate::comptime_patch::Route::Real(_)) => {
                self.patch_declined.fetch_add(1, Ordering::Relaxed);
                Ok(None)
            }
            Err(bug) => {
                self.patch_bugs.fetch_add(1, Ordering::Relaxed);
                let error = CallError::Failed(bug.to_string());
                let refused = RunRefused { host: error.host_error(), call: Some(error) };
                self.report(Finding::PatchBug(bug));
                Err(refused)
            }
        }
    }

    /// Why `def`'s crate cannot run it, when that is why a call of it was refused: the same
    /// finding [`ProcMacros::run`] files for it (the crate unregistered, its module missing under
    /// the key asked or unreadable, no such export, a module that does not load), so the caller
    /// can name the reason at the call (blaze-scope call_refusal.rs). `None`: the module can run
    /// it (a refusal was the run's own), or `def` is no proc macro. Asks nothing new: a load is
    /// the runtime's kept answer.
    pub fn refusal_of(&self, def: &MacroDefinition<'_>) -> Option<Finding> {
        let MacroKind::ProcMacro { krate, kind } = def.kind() else { return None };
        let Some(macro_crate) = self.crates.iter().find(|it| it.key == krate) else { return Some(Finding::UnknownCrate { krate }) };
        let name = def.proc_name().unwrap_or("");
        let module = match macro_crate.resolve_module() {
            Ok(module) => module,
            Err(error) => {
                if self.comptime_patch_enabled && crate::comptime_patch::has_patch(&macro_crate.label, kind, name) {
                    return None;
                }
                let (name, version) = macro_crate.label.split_once(' ').unwrap_or((&macro_crate.label, ""));
                return Some(Finding::MissingModule { name: name.to_owned(), version: version.to_owned(), why: error.to_string() });
            }
        };
        if module.find(kind, name).is_none() {
            if self.comptime_patch_enabled && crate::comptime_patch::has_patch(&macro_crate.label, kind, name) {
                return None;
            }
            return Some(Finding::NoSuchMacro { krate: macro_crate.label.clone(), name: name.to_owned(), kind });
        }
        if module.native_dylib.is_some() {
            return None;
        }
        match macro_crate.loaded(self.runtime, module) {
            Ok(_) => None,
            Err(error) => Some(Finding::Unloadable { krate: macro_crate.label.clone(), error }),
        }
    }

    /// Runs the proc macro `def` on `call`, expanded in `package` at `edition`: from its record,
    /// or run and kept. Its error is what blaze-expand takes; the finding it made is kept.
    pub fn run<'a>(&self, def: &MacroDefinition<'_>, call: &ProcCall<'_>, edition: Edition, package: &Arc<Package>, alloc: Alloc<'a>) -> Result<Produced<'a>, HostError> {
        self.run_why(def, call, edition, package, alloc).map_err(|refused| refused.host)
    }

    /// [`ProcMacros::run`], whose error also holds, when the run itself stopped, why
    /// ([`RunRefused::call`]): what a caller that keeps a refused call's reason (blaze-cli's
    /// names jobs, into the names record's row) names it by (rule 19).
    pub fn run_why<'a>(&self, def: &MacroDefinition<'_>, call: &ProcCall<'_>, edition: Edition, package: &Arc<Package>, alloc: Alloc<'a>) -> Result<Produced<'a>, RunRefused> {
        let refused = RunRefused::bare(HostWhy::Refused);
        let failed = RunRefused::bare(HostWhy::Failed);
        let MacroKind::ProcMacro { krate, kind } = def.kind() else { return Err(refused) };
        let Some(macro_crate) = self.crates.iter().find(|it| it.key == krate) else {
            self.report(Finding::UnknownCrate { krate });
            return Err(refused);
        };
        let name = def.proc_name().unwrap_or("");
        let module = match macro_crate.resolve_module() {
            Ok(module) => module,
            Err(error) => {
                // Default built-in comptime patch fast path: expand patched crates (`serde_derive`,
                // `bytemuck_derive`, `thiserror-impl`, `derive_more`, `strum_macros`, `paste`) in-process
                // even when no `.dylib`/`.wasm` proc-macro module has been compiled!
                if self.comptime_patch_enabled && crate::comptime_patch::has_patch(&macro_crate.label, kind, name) {
                    // Declined: the real macro's call, and it has no module (below).
                    if let Some(produced) = self.patch_route(macro_crate, kind, name, call, edition, alloc)? {
                        return Ok(produced);
                    }
                }
                if !macro_crate.reported.swap(true, Ordering::Relaxed) {
                    let (name, version) = macro_crate.label.split_once(' ').unwrap_or((&macro_crate.label, ""));
                    self.report(Finding::MissingModule { name: name.to_owned(), version: version.to_owned(), why: error.to_string() });
                }
                return Err(refused);
            }
        };
        let Some(export) = module.find(kind, name) else {
            self.report(Finding::NoSuchMacro { krate: macro_crate.label.clone(), name: name.to_owned(), kind });
            return Err(refused);
        };
        // Default built-in comptime patch: the patch's predicate decides the call's one route
        // before anything runs. Accepted: expanded in-process in microseconds without touching
        // the disk proc-macro answer store (never the real proc macro's `base_key`). Declined:
        // the real macro (its record, native or wasm module) runs it. Accepted and then failed:
        // the call fails as a patch bug; the real macro is not run after it (rule 3).
        if self.comptime_patch_enabled && crate::comptime_patch::has_patch(&macro_crate.label, kind, &export.name) {
            if let Some(produced) = self.patch_route(macro_crate, kind, &export.name, call, edition, alloc)? {
                return Ok(produced);
            }
        }
        let parts = self.runtime.parts();
        let mut mark = parts.start();
        let base = base_key(&module.wasm_sha256, export, edition, call);
        mark.lap(Part::Key);
        let found = self.slot(package).and_then(|slot| Ok((slot.results.find(self.store, &base, package, &slot.verdicts, call.file.ok(), edition, alloc)?, slot)));
        mark.lap(Part::Find);
        let slot = match found {
            Ok((Some(produced), _)) => return Ok(produced),
            Ok((None, slot)) => slot,
            Err(error) => {
                self.report(Finding::Record { base, error });
                return Err(failed);
            }
        };
        // Native zero-Wasm fast path (D175): expand directly via `NativeServerPool` on host `.dylib`/`.so`.
        if let Some(ref dylib) = module.native_dylib {
            let listed_dir: blaze_own::AString<'_>;
            let member_joined;
            let raw_dir: &Path = match &package.files {
                crate::sandbox::Files::Folder(dir) => dir.as_path(),
                crate::sandbox::Files::Member { workspace, root } => {
                    let seen = root.seen().to_string();
                    // A member's root is seen under `/workspace`; any other is no place in the
                    // workspace to run in (rule 3: refused, never the workspace root instead).
                    let Some(rel) = seen.strip_prefix("/workspace") else {
                        let why = format!("the package root `{seen}` is not under `/workspace`; the native proc-macro server has no directory to run `{}` in", export.name);
                        return Err(self.native_refused(macro_crate, export, base, why));
                    };
                    let rel = rel.trim_start_matches('/');
                    // An empty workspace path would be the process's directory (ambient).
                    if workspace.as_os_str().is_empty() {
                        let why = format!("the workspace of the package root `{seen}` has an empty path; the native proc-macro server has no directory to run `{}` in", export.name);
                        return Err(self.native_refused(macro_crate, export, base, why));
                    }
                    if rel.is_empty() {
                        workspace.as_path()
                    } else {
                        member_joined = workspace.join(rel);
                        member_joined.as_path()
                    }
                }
                crate::sandbox::Files::Listed(listed) => {
                    if let Some((sub, commit)) = listed.iter().find_map(|(p, b)| match b {
                        crate::sandbox::ListedBytes::Submodule(c) => Some((p.as_str(), *c)),
                        _ => None,
                    }) {
                        let mut hex = blaze_own::AString::new_in(alloc);
                        for byte in commit {
                            let _ = core::fmt::Write::write_fmt(&mut hex, format_args!("{byte:02x}"));
                        }
                        let why = format!(
                            "package contains unpopulated git submodule `{sub}` at commit {hex}; native proc-macro materialization refuses unpopulated submodules"
                        );
                        return Err(self.native_refused(macro_crate, export, base, why));
                    }
                    // Materialize all safe relative files from the fetched crate once by content
                    // digest so proc macros (`proc-macro-crate`, `i18n-embed-fl`, `jsonrpsee`,
                    // `rust-embed`, etc.) can read any package file under `$CARGO_MANIFEST_DIR`.
                    let staging = std::env::temp_dir().join("blaze-pm-manifests");
                    let seq = self.stage_seq.fetch_add(1, Ordering::Relaxed);
                    listed_dir = match materialize_listed_in(&staging, &package.files, seq, alloc) {
                        Ok(dir) => dir,
                        Err(why) => {
                            let why = format!("the native proc-macro server has no package directory to run `{}` in: {why}", export.name);
                            return Err(self.native_refused(macro_crate, export, base, why));
                        }
                    };
                    Path::new(listed_dir.as_str())
                }
            };
            // The package's directory as the server will see it: one that does not resolve is
            // an error naming it (rule 3: never the unresolved path instead).
            let real_dir: String = match fs::canonicalize(raw_dir) {
                Ok(resolved) => resolved.to_string_lossy().into_owned(),
                Err(error) => {
                    let why = format!("the package directory `{}` of `{}` does not resolve: {error}", raw_dir.display(), export.name);
                    return Err(self.native_refused(macro_crate, export, base, why));
                }
            };
            let manifest_path = Path::new(&real_dir).join("Cargo.toml").to_string_lossy().into_owned();
            let mut orig_manifest_dir = None;
            let mut env_refs: Vec<(&str, &str)> = Vec::new();
            let mut had_dir = false;
            let mut had_path = false;
            for (k, v) in package.env.vars() {
                if k == "CARGO_MANIFEST_DIR" {
                    orig_manifest_dir = Some(v);
                    env_refs.push((k, real_dir.as_str()));
                    had_dir = true;
                    continue;
                }
                if k == "CARGO_MANIFEST_PATH" {
                    env_refs.push((k, manifest_path.as_str()));
                    had_path = true;
                    continue;
                }
                env_refs.push((k, v));
            }
            if !had_dir {
                env_refs.push(("CARGO_MANIFEST_DIR", real_dir.as_str()));
            }
            if !had_path {
                env_refs.push(("CARGO_MANIFEST_PATH", manifest_path.as_str()));
            }
            let path_remap = orig_manifest_dir.map(|orig| (real_dir.as_str(), orig));
            match self.native_pool.expand_macro(dylib, &export.name, call, edition, &env_refs, Some(real_dir.as_str()), path_remap, alloc) {
                Ok(produced) => {
                    let mut mark = parts.start();
                    let kept = slot.results.insert(self.store, base, &produced);
                    mark.lap(Part::Keep);
                    if let Err(error) = kept {
                        self.report(Finding::Record { base, error });
                    }
                    return Ok(produced);
                }
                Err(err) => {
                    let expand_err = ExpandError {
                        krate: macro_crate.label.clone(),
                        name: export.name.clone(),
                        error: CallError::Failed(err.to_string()),
                    };
                    let refused = RunRefused { host: expand_err.error.host_error(), call: Some(expand_err.error.clone()) };
                    self.report(Finding::Call { base, error: expand_err });
                    return Err(refused);
                }
            }
        }
        let loaded = macro_crate.loaded(self.runtime, module);
        mark.lap(Part::Load);
        let loaded = match loaded {
            Ok(loaded) => loaded,
            Err(error) => {
                if !macro_crate.reported.swap(true, Ordering::Relaxed) {
                    self.report(Finding::Unloadable { krate: macro_crate.label.clone(), error });
                }
                return Err(failed);
            }
        };
        use crate::ShareArc as _;
        match self.runtime.expand(&loaded, export, call, edition, package.share_arc(), self.limits, alloc) {
            Ok(ran) => {
                let mut mark = parts.start();
                let kept = slot.results.insert(self.store, base, &ran.produced);
                mark.lap(Part::Keep);
                if let Err(error) = kept {
                    self.report(Finding::Record { base, error });
                }
                Ok(ran.produced)
            }
            Err(error) => {
                let refused = RunRefused { host: error.error.host_error(), call: Some(error.error.clone()) };
                self.report(Finding::Call { base, error });
                Err(refused)
            }
        }
    }
}

/// A call [`ProcMacros::run_why`] gave no expansion: the error blaze-expand takes, and, when the
/// module ran and its run stopped (a limit, the sandbox refusing a path, a variable this build
/// does not know, a failure), that run's error, whose words name what stopped it as the macro
/// saw it. `None`: the run never started (the crate unregistered, its module missing or not
/// loading, no such export, its record unreadable): the finding kept, and the module's
/// refusal ([`ProcMacros::refusal_of`]), name why.
#[derive(Clone, Debug)]
pub struct RunRefused {
    pub host: HostError,
    pub call: Option<CallError>,
}

impl RunRefused {
    fn bare(why: HostWhy) -> RunRefused {
        RunRefused { host: HostError { ask: HostAsk::ProcMacro, why }, call: None }
    }
}

/// Whether `error` is a limit, a refusal or a failure: [`CallError::host_error`]'s `why`.
pub fn cause(error: &CallError) -> HostWhy {
    error.host_error().why
}

/// A kept answer's sandbox read asked again: what the read `subject` (a
/// [`blaze_expand::ReadKind::ProcMacro`] read of a [`Produced`]'s reads: `env:NAME`,
/// `file:path`, `dir:path` or `stat:path`, paths from the package's root) is answered by now
/// in `package`, in the form the run recorded it: [`blaze_expand::ReadAnswer::Absent`], or
/// [`blaze_expand::ReadAnswer::Digest`] of the variable's value, the file's bytes, the
/// folder's sorted listing, or the kind and length. A kept answer is today's exactly when
/// each of its reads is answered now as its list says. `Err`: a subject of no known form,
/// which no run records.
pub fn read_now(package: &Package, subject: &str) -> Result<blaze_expand::ReadAnswer, crate::sandbox::UnknownSubject> {
    crate::sandbox::answer_now(package, subject).map(|now| now.map_or(blaze_expand::ReadAnswer::Absent, blaze_expand::ReadAnswer::Digest))
}

/// An expansion's outside for one crate: `inner`'s environment, cfg, includes and places, and
/// its proc macros run by `procs` in `package` at `edition`.
pub struct ProcCx<'p, 'r, C> {
    pub inner: C,
    pub procs: &'p ProcMacros<'r>,
    pub package: Arc<Package>,
    pub edition: Edition,
}

impl<C: ExpandCx> ExpandCx for ProcCx<'_, '_, C> {
    fn env(&self, name: &str) -> Result<Option<&str>, HostError> {
        self.inner.env(name)
    }

    fn cfg(&self, predicate: &TokenStream<'_>) -> Result<bool, HostError> {
        self.inner.cfg(predicate)
    }

    fn include(&self, path: &str, how: IncludeAs) -> Result<Included<'_>, HostError> {
        self.inner.include(path, how)
    }

    fn place(&self, what: PlaceOf) -> Result<Place<'_>, HostError> {
        self.inner.place(what)
    }

    // A wrapper answers what its inner host answers, for a told call too (the default would
    // ask the inner `place` and lose the call).
    fn place_of_call(&self, what: PlaceOf, call: u32) -> Result<Place<'_>, HostError> {
        self.inner.place_of_call(what, call)
    }

    fn run_proc_macro<'a>(&self, def: &MacroDefinition<'_>, call: ProcCall<'_>, alloc: Alloc<'a>) -> Result<Produced<'a>, HostError> {
        self.procs.run(def, &call, self.edition, &self.package, alloc)
    }
}

/// Validates a relative path from [`crate::sandbox::Files::Listed`], refusing empty paths,
/// NUL bytes, backslashes, absolute prefixes, `.` and `..` traversal components.
fn safe_rel_path(name: &str) -> bool {
    if name.is_empty() || name.as_bytes().contains(&0) || name.contains('\\') {
        return false;
    }
    if name.split('/').any(|seg| seg.is_empty() || seg == "." || seg == "..") {
        return false;
    }
    let mut saw_normal = false;
    for comp in Path::new(name).components() {
        match comp {
            Component::Normal(part) if !part.is_empty() => saw_normal = true,
            _ => return false,
        }
    }
    saw_normal
}

/// Materializes all safe relative files from [`crate::sandbox::Files::Listed`] under
/// `base/<tree-hex>/`, keyed by a SHA-256 digest of the canonically sorted `(name, bytes)`
/// list. Uses a unique staging directory + atomic rename + sibling `<tree-hex>.ready` marker
/// so concurrent workers never observe a half-populated tree and reuse the directory across runs.
///
/// Every listed file is written or the call is refused ([`Unmaterialized`], rule 3): a path
/// that would leave the directory, an empty list, or a failed write never runs the macro on a
/// partial tree or none. Submodules are refused by the caller before this runs.
fn materialize_listed_in<'a>(base: &Path, files: &crate::sandbox::Files, seq: u64, alloc: Alloc<'a>) -> Result<blaze_own::AString<'a>, Unmaterialized> {
    use core::fmt::Write as _;

    let crate::sandbox::Files::Listed(files) = files else {
        return Err(Unmaterialized::NotListed);
    };
    let mut entries: blaze_own::Vec<(&str, &[u8]), Alloc<'a>> = blaze_own::Vec::new_in(alloc);
    for (name, bytes) in files.iter() {
        if matches!(bytes, crate::sandbox::ListedBytes::Submodule(_)) {
            continue;
        }
        if !safe_rel_path(name) {
            return Err(Unmaterialized::UnsafePath { path: name.as_str().to_owned() });
        }
        entries.push((name.as_str(), bytes.as_slice()));
    }
    if entries.is_empty() {
        return Err(Unmaterialized::Empty);
    }
    entries.sort_by(|a, b| a.0.cmp(b.0));

    let mut hasher = blaze_sha256::Sha256::new();
    hasher.update(b"blaze-pm-listed-tree-v1\0");
    for &(name, bytes) in entries.iter() {
        let name_len = u64::try_from(name.len()).unwrap_or(u64::MAX);
        let bytes_len = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
        hasher.update(&name_len.to_le_bytes());
        hasher.update(name.as_bytes());
        hasher.update(&bytes_len.to_le_bytes());
        hasher.update(bytes);
    }
    let digest = hasher.finish();
    let mut hex_buf = blaze_own::AString::new_in(alloc);
    for b in digest {
        let _ = write!(&mut hex_buf, "{b:02x}");
    }
    let hex = hex_buf.as_str();

    let dir = base.join(hex);
    let mut ready_name = blaze_own::AString::new_in(alloc);
    let _ = write!(&mut ready_name, "{hex}.ready");
    let ready = base.join(ready_name.as_str());

    if !(ready.is_file() && dir.is_dir()) {
        let pid = std::process::id();
        let mut stage_name = blaze_own::AString::new_in(alloc);
        let _ = write!(&mut stage_name, ".stage-{hex}-{pid}-{seq}");
        let stage = base.join(stage_name.as_str());

        let io = |step: &'static str, path: &Path| {
            let path = path.to_string_lossy().into_owned();
            move |error: std::io::Error| Unmaterialized::Io { step, path, error }
        };
        // A stage left by an earlier run of this same pid and seq: absent is the usual case.
        match fs::remove_dir_all(&stage) {
            Ok(()) => {}
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
            Err(error) => return Err(io("clear the stage", &stage)(error)),
        }
        let staged = (|| -> Result<(), Unmaterialized> {
            fs::create_dir_all(&stage).map_err(io("create the stage", &stage))?;
            for &(rel, bytes) in entries.iter() {
                let dest = stage.join(rel);
                if let Some(parent) = dest.parent() {
                    fs::create_dir_all(parent).map_err(io("create a directory", parent))?;
                }
                fs::write(&dest, bytes).map_err(io("write a file", &dest))?;
            }
            Ok(())
        })();
        if let Err(error) = staged {
            // The stage is this call's own scratch; the error above is the one reported.
            let _ = fs::remove_dir_all(&stage);
            return Err(error);
        }
        if let Err(error) = fs::rename(&stage, &dir) {
            let _ = fs::remove_dir_all(&stage);
            // Another worker published the same digest first: its tree is this one.
            if !dir.is_dir() {
                return Err(io("publish the tree", &dir)(error));
            }
        }
        let mut ready_tmp_name = blaze_own::AString::new_in(alloc);
        let _ = write!(&mut ready_tmp_name, ".ready-{hex}-{pid}-{seq}");
        let ready_tmp = base.join(ready_tmp_name.as_str());
        fs::write(&ready_tmp, b"1").map_err(io("write the ready marker", &ready_tmp))?;
        fs::rename(&ready_tmp, &ready).map_err(io("publish the ready marker", &ready))?;
    }

    let mut out = blaze_own::AString::new_in(alloc);
    out.push_str(dir.to_str().ok_or_else(|| Unmaterialized::NotUtf8 { path: dir.to_string_lossy().into_owned() })?);
    Ok(out)
}

/// Why a listed package's files could not be written for the native proc-macro server.
#[derive(Debug)]
enum Unmaterialized {
    /// The package's files are not a list (a folder or a member is used in place).
    NotListed,
    /// A listed path would leave the package's directory.
    UnsafePath { path: String },
    /// The list holds no file.
    Empty,
    /// A step of writing the tree failed.
    Io { step: &'static str, path: String, error: std::io::Error },
    /// The tree's directory is not UTF-8, so no environment variable can name it.
    NotUtf8 { path: String },
}

impl std::fmt::Display for Unmaterialized {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Unmaterialized::NotListed => write!(f, "the package's files are not a list"),
            Unmaterialized::UnsafePath { path } => write!(f, "the listed path `{path}` would leave the package's directory"),
            Unmaterialized::Empty => write!(f, "the package lists no file"),
            Unmaterialized::Io { step, path, error } => write!(f, "could not {step} `{path}`: {error}"),
            Unmaterialized::NotUtf8 { path } => write!(f, "the package's directory `{path}` is not UTF-8"),
        }
    }
}

#[cfg(test)]
mod listed_dir_tests {
    use super::{Arc, Path, Unmaterialized, fs, materialize_listed_in, safe_rel_path};
    use crate::sandbox::{Files, ListedBytes};

    fn listed<const N: usize>(items: [(&str, &'static [u8]); N]) -> Files {
        Files::Listed(Arc::from(items.map(|(name, bytes)| (name.into(), ListedBytes::Static(bytes)))))
    }

    #[test]
    fn safe_rel_path_rejects_traversal_and_unsafe_paths() {
        assert!(safe_rel_path("Cargo.toml"));
        assert!(safe_rel_path("i18n/en-US/age.ftl"));
        for bad in ["", "/etc/passwd", "../escape", "a/../b", "./a", "a/./b", "a//b", "a\0b", r"a\b"] {
            assert!(!safe_rel_path(bad), "expected {bad:?} to be rejected");
        }
    }

    #[test]
    fn materializes_all_files_reuses_and_keys_by_full_tree() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let mut root_str = blaze_own::AString::new_in(alloc);
        {
            use core::fmt::Write as _;
            let _ = write!(&mut root_str, "/tmp/blaze-hook-listed-test-{}", core::ptr::from_ref(&heap) as usize);
        }
        let root = Path::new(root_str.as_str());
        let _ = fs::remove_dir_all(root);

        let files_a = listed([
            ("Cargo.toml", b"[package]\nname = \"age\"\n".as_slice()),
            ("i18n.toml", b"fallback_language = \"en-US\"\n[fluent]\nassets_dir = \"i18n\"\n".as_slice()),
            ("i18n/en-US/age.ftl", b"err-decryption = Decryption failed\n".as_slice()),
            ("../escape.txt", b"must not be written".as_slice()),
            ("/abs.txt", b"must not be written".as_slice()),
        ]);
        let files_a_reordered = listed([
            ("i18n/en-US/age.ftl", b"err-decryption = Decryption failed\n".as_slice()),
            ("Cargo.toml", b"[package]\nname = \"age\"\n".as_slice()),
            ("i18n.toml", b"fallback_language = \"en-US\"\n[fluent]\nassets_dir = \"i18n\"\n".as_slice()),
        ]);
        let files_b = listed([
            ("Cargo.toml", b"[package]\nname = \"age\"\n".as_slice()),
            ("i18n.toml", b"fallback_language = \"fr\"\n".as_slice()),
        ]);

        // A listed path that would leave the directory refuses the whole tree (never a partial
        // tree with that file quietly left out), and writes nothing outside it.
        let escaped = materialize_listed_in(root, &files_a, 0, alloc);
        assert!(matches!(&escaped, Err(Unmaterialized::UnsafePath { path }) if path == "../escape.txt"), "{escaped:?}");
        assert!(!root.join("escape.txt").exists(), "traversal path must not escape");

        let dir1_s = materialize_listed_in(root, &files_a_reordered, 0, alloc).expect("materializes safe files");
        let dir1 = Path::new(dir1_s.as_str());
        assert_eq!(fs::read(dir1.join("Cargo.toml")).unwrap(), b"[package]\nname = \"age\"\n");
        assert_eq!(fs::read(dir1.join("i18n.toml")).unwrap(), b"fallback_language = \"en-US\"\n[fluent]\nassets_dir = \"i18n\"\n");
        assert_eq!(fs::read(dir1.join("i18n/en-US/age.ftl")).unwrap(), b"err-decryption = Decryption failed\n");
        assert!(!dir1.join(".ready").exists(), "marker must live outside the package dir");

        // Reordered identical files reuse the exact same content-addressed directory.
        let files_a_sorted = listed([
            ("Cargo.toml", b"[package]\nname = \"age\"\n".as_slice()),
            ("i18n.toml", b"fallback_language = \"en-US\"\n[fluent]\nassets_dir = \"i18n\"\n".as_slice()),
            ("i18n/en-US/age.ftl", b"err-decryption = Decryption failed\n".as_slice()),
        ]);
        let dir2_s = materialize_listed_in(root, &files_a_sorted, 1, alloc).expect("reuses tree");
        assert_eq!(dir1_s.as_str(), dir2_s.as_str());

        // Simulating a race where another worker published `dir` before writing `.ready`:
        // removing `.ready` and re-running with a different seq still succeeds and restores `.ready`.
        let hex = dir1.file_name().and_then(|s| s.to_str()).expect("hex dir name");
        let mut ready_name = blaze_own::AString::new_in(alloc);
        {
            use core::fmt::Write as _;
            let _ = write!(&mut ready_name, "{hex}.ready");
        }
        let ready = root.join(ready_name.as_str());
        assert!(ready.is_file(), "ready marker must be created");
        let _ = fs::remove_file(&ready);
        let dir_race_s = materialize_listed_in(root, &files_a_sorted, 2, alloc).expect("handles existing dir race");
        assert_eq!(dir1_s.as_str(), dir_race_s.as_str());
        assert!(ready.is_file(), "ready marker must be restored");

        // Changing a non-Cargo.toml file produces a distinct directory digest.
        let dir3_s = materialize_listed_in(root, &files_b, 3, alloc).expect("distinct tree");
        assert_ne!(dir1_s.as_str(), dir3_s.as_str());

        // An empty list, or one with an unsafe path, is a named refusal.
        assert!(matches!(materialize_listed_in(root, &listed([]), 4, alloc), Err(Unmaterialized::Empty)));
        assert!(matches!(
            materialize_listed_in(root, &listed([("/bad", b"y".as_slice())]), 5, alloc),
            Err(Unmaterialized::UnsafePath { .. })
        ));
        // A folder is not materialized (it is used in place).
        assert!(matches!(materialize_listed_in(root, &Files::Folder(root.to_path_buf()), 6, alloc), Err(Unmaterialized::NotListed)));

        let _ = fs::remove_dir_all(root);
    }
}
