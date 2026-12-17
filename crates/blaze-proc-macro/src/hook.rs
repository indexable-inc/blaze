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

use std::{
    path::Path,
    ptr,
    sync::{
        Arc,
        atomic::{AtomicBool, AtomicPtr, AtomicU64, Ordering},
    },
};

use blaze_expand::{
    BlazeEdition, Edition, ExpandCx, HostAsk, HostError, HostWhy, IncludeAs, Included, MacroDefinition, MacroKind, Place, PlaceOf, ProcCall, ProcKind,
    Produced, TokenStream,
};
use blaze_id::{ContentId, CrateItemKey};
use blaze_own::{Alloc, SharedAlloc};
use bstd::sync::PublishOnce;

use crate::{
    guarded::{Scratch, SharedGuarded, shared_guard},
    host::{CallError, CompiledFinding, ExpandError, Limits, Loaded, Runtime, RuntimeError},
    module::{Exported, ModuleError, ModuleRecord, Source},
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
    /// Identity of the producing compiler/builder (`CrateId::compiler`, Rule 21).
    pub compiler: &'c str,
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

impl core::fmt::Display for AddError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match &self.why {
            AddWhy::Closure(e) => write!(f, "macro crate {} {}: its dependency closure: {e:?}", self.name, self.version),
            AddWhy::Module(e) => write!(f, "macro crate {} {}: {e}", self.name, self.version),
        }
    }
}

impl core::error::Error for AddError {}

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

impl core::fmt::Display for Finding {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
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

/// A crate label alone never authorizes a patch. Only the elision gate can
/// grant synthetic exports, including the archive-audited identity macro.
enum PatchProvenance {
    Elided(SharedGuarded<'static, blaze_own::cap::Vec<Exported>>),
    VerifiedRegistry,
    Unverified,
}

impl PatchProvenance {
    fn reached(locked: &crate::module::LockedPackages<'_, '_>, reached: &Reached<'_>) -> Self {
        match reached.source {
            Source::Registry { checksum } if !checksum.is_empty()
                && locked.has_registry_checksum(reached.name, reached.version, checksum)
                && crate::patches::supports_proc_macro_version(reached.name, reached.version) => Self::VerifiedRegistry,
            Source::Registry { .. } | Source::Path { .. } | Source::Git { .. } => Self::Unverified,
        }
    }

    fn admitted(&self, mode: ComptimePatch) -> bool {
        match self {
            Self::Elided(_) | Self::VerifiedRegistry => mode == ComptimePatch::On,
            Self::Unverified => false,
        }
    }
}

/// One registered macro crate.
struct MacroCrate {
    key: CrateItemKey,
    /// `name version`.
    label: String,
    module: Result<ModuleRecord, ModuleError>,
    provenance: PatchProvenance,
    /// Module store root (`<home>/.blaze`) for late-published modules compiled on demand by a
    /// `MacroModule` task after `ProcRunner` was initialized.
    module_store: Option<std::path::PathBuf>,
    /// Populated once when an initially-`Missing` module is published to `module_store` later in
    /// the same command.
    published: AtomicList<Result<ModuleRecord, ModuleError>>,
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
                if let Some(module) = self.published.iter().next() {
                    return module.as_ref();
                }
                if let (Some(store), ModuleError::Missing { name, version, key }) = (&self.module_store, error) {
                    let record = crate::module::read_module_by_key(store, key.clone(), name, version);
                    if matches!(record, Err(ModuleError::Missing { .. })) {
                        return match self.published.iter().next() {
                            Some(module) => module.as_ref(),
                            None => Err(error),
                        };
                    }
                    // Unlike a failed PublishOnce::set followed by get, this returns the
                    // winning record even when two readers publish concurrently.
                    let (published, _) = self.published.insert_if_absent(record, |_, _| true);
                    return published.as_ref();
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

/// Lock-free Treiber stack allocated in `SharedAlloc<'static>` for single-direction reporting
/// (`push` + `take_all`). Requires only `T: Send` (never dereferences `&T` concurrently).
struct AtomicStack<T> {
    head: AtomicPtr<AtomicNode<T>>,
    alloc: SharedAlloc<'static>,
}

// SAFETY: `AtomicStack<T>` transfers ownership of `T` across threads via Acquire/Release CAS on `head`.
unsafe impl<T: Send> Send for AtomicStack<T> {}
// SAFETY: Concurrent callers only push unlinked nodes or atomically swap out the whole chain;
// no shared `&T` reference is ever created.
unsafe impl<T: Send> Sync for AtomicStack<T> {}

impl<T> AtomicStack<T> {
    fn new(alloc: SharedAlloc<'static>) -> Self {
        Self { head: AtomicPtr::new(ptr::null_mut()), alloc }
    }

    fn push(&self, value: T) {
        let node = AtomicNode::allocate(value, self.alloc);
        let mut head = self.head.load(Ordering::Relaxed);
        loop {
            // SAFETY: `node` is exclusively owned by this thread until the CAS below publishes it.
            unsafe { (*node).next = head };
            match self.head.compare_exchange_weak(head, node, Ordering::Release, Ordering::Relaxed) {
                Ok(_) => return,
                Err(seen) => head = seen,
            }
        }
    }

    fn drain_into(&self, mut emit: impl FnMut(T)) {
        let mut cur = self.head.swap(ptr::null_mut(), Ordering::AcqRel);
        while !cur.is_null() {
            // SAFETY: `swap(null_mut(), AcqRel)` transferred exclusive ownership of the entire
            // chain to this call; each node was allocated with `self.alloc`.
            let boxed = unsafe { blaze_own::Box::from_raw_in(cur, self.alloc) };
            let node = blaze_own::Box::into_inner(boxed);
            cur = node.next;
            emit(node.value);
        }
    }
}

impl<T> Drop for AtomicStack<T> {
    fn drop(&mut self) {
        // SAFETY: Exclusive access to the chain, allocated by self.alloc.
        unsafe { AtomicNode::drop_chain(*self.head.get_mut(), self.alloc) };
    }
}

/// Lock-free append-only list allocated in `SharedAlloc<'static>`, supporting wait-free lookup
/// and iteration, and deduplicated concurrent insert (one home shared across `hook`, `host`, and
/// `probe_clang`, Rule 30).
struct AtomicNode<T> {
    value: T,
    next: *mut AtomicNode<T>,
}

impl<T> AtomicNode<T> {
    fn allocate(value: T, alloc: SharedAlloc<'static>) -> *mut Self {
        let node = Self { value, next: ptr::null_mut() };
        blaze_own::Box::into_raw_with_allocator(blaze_own::Box::new_in(node, alloc)).0
    }

    /// # Safety
    /// The caller must own the entire chain exclusively and supply its original allocator.
    unsafe fn drop_chain(mut cur: *mut Self, alloc: SharedAlloc<'static>) {
        while !cur.is_null() {
            // SAFETY: Each node is a live, exclusively owned box in alloc by the caller's contract.
            let boxed = unsafe { blaze_own::Box::from_raw_in(cur, alloc) };
            cur = boxed.next;
        }
    }
}

pub(crate) struct AtomicList<T> {
    head: AtomicPtr<AtomicNode<T>>,
    count: core::sync::atomic::AtomicUsize,
    alloc: SharedAlloc<'static>,
}

// SAFETY: `AtomicList<T>` transfers ownership of `T` across threads via Acquire/Release CAS on `head`.
unsafe impl<T: Send> Send for AtomicList<T> {}
// SAFETY: Concurrent readers traverse immutable nodes published with Release; nodes are only
// freed in `Drop` once exclusive `&mut self` is held.
unsafe impl<T: Send + Sync> Sync for AtomicList<T> {}

impl<T> AtomicList<T> {
    pub(crate) fn new(alloc: SharedAlloc<'static>) -> Self {
        Self {
            head: AtomicPtr::new(ptr::null_mut()),
            count: core::sync::atomic::AtomicUsize::new(0),
            alloc,
        }
    }

    pub(crate) fn len(&self) -> usize {
        self.count.load(Ordering::Acquire)
    }

    pub(crate) fn find(&self, mut pred: impl FnMut(&T) -> bool) -> Option<&T> {
        self.iter().find(|value| pred(*value))
    }

    /// Inserts `value` if no existing entry matches `same`, returning `(&entry, inserted_here)`.
    pub(crate) fn insert_if_absent(&self, value: T, mut same: impl FnMut(&T, &T) -> bool) -> (&T, bool) {
        let (entry, matched) = self.insert_checked(value, |existing, candidate| same(existing, candidate).then_some(()));
        (entry, matched.is_none())
    }

    /// Inserts `value` if `check(existing, candidate)` returns `None` for all existing entries;
    /// otherwise drops `value` and returns the first `Some(result)`.
    pub(crate) fn try_insert_with<E>(
        &self,
        value: T,
        check: impl FnMut(&T, &T) -> Option<Result<(), E>>,
    ) -> Result<(), E> {
        self.insert_checked(value, check).1.unwrap_or(Ok(()))
    }

    /// Return the matching entry and check result, or the newly published entry and None.
    fn insert_checked<R>(&self, value: T, mut check: impl FnMut(&T, &T) -> Option<R>) -> (&T, Option<R>) {
        let node = AtomicNode::allocate(value, self.alloc);
        let mut checked_to: *mut AtomicNode<T> = ptr::null_mut();
        loop {
            let head = self.head.load(Ordering::Acquire);
            let mut cur = head;
            while cur != checked_to {
                // SAFETY: The append-only chain reaches checked_to, so cur is a live
                // published node until self drops while it differs from checked_to.
                let existing = unsafe { &*cur };
                // SAFETY: The initialized candidate remains exclusively owned until publication.
                let candidate = unsafe { &(*node).value };
                if let Some(res) = check(&existing.value, candidate) {
                    // SAFETY: `node` was never published; drop it in `self.alloc`.
                    drop(unsafe { blaze_own::Box::from_raw_in(node, self.alloc) });
                    return (&existing.value, Some(res));
                }
                cur = existing.next;
            }
            // SAFETY: `node` is still unlinked and exclusively owned here.
            unsafe { (*node).next = head };
            match self.head.compare_exchange_weak(head, node, Ordering::AcqRel, Ordering::Acquire) {
                Ok(_) => {
                    self.count.fetch_add(1, Ordering::Release);
                    // SAFETY: The published node lives until self drops.
                    return (unsafe { &(*node).value }, None);
                }
                Err(_) => checked_to = head,
            }
        }
    }

    #[cfg(test)]
    pub(crate) fn prepend(&self, value: T, count_as_new: bool) {
        let node = AtomicNode::allocate(value, self.alloc);
        let mut head = self.head.load(Ordering::Relaxed);
        loop {
            // SAFETY: `node` is unlinked and exclusively owned here.
            unsafe { (*node).next = head };
            match self.head.compare_exchange_weak(head, node, Ordering::Release, Ordering::Relaxed) {
                Ok(_) => {
                    if count_as_new {
                        self.count.fetch_add(1, Ordering::Release);
                    }
                    return;
                }
                Err(seen) => head = seen,
            }
        }
    }

    pub(crate) fn iter(&self) -> AtomicListIter<'_, T> {
        AtomicListIter { cur: self.head.load(Ordering::Acquire), _marker: core::marker::PhantomData }
    }
}

impl<T> Drop for AtomicList<T> {
    fn drop(&mut self) {
        // SAFETY: Exclusive access to the chain, allocated by self.alloc.
        unsafe { AtomicNode::drop_chain(*self.head.get_mut(), self.alloc) };
    }
}

pub(crate) struct AtomicListIter<'a, T> {
    cur: *mut AtomicNode<T>,
    _marker: core::marker::PhantomData<&'a T>,
}

impl<'a, T> Iterator for AtomicListIter<'a, T> {
    type Item = &'a T;

    fn next(&mut self) -> Option<&'a T> {
        if self.cur.is_null() {
            return None;
        }
        // SAFETY: Node lives for `'a` (borrowed from `&'a AtomicList<T>`).
        let node = unsafe { &*self.cur };
        self.cur = node.next;
        Some(&node.value)
    }
}

/// The hook: see the module's doc.
pub struct ProcMacros<'r> {
    runtime: &'r Runtime,
    store: &'r DirStore,
    limits: Limits,
    crates: SharedGuarded<'static, blaze_own::cap::Vec<MacroCrate>>,
    findings: AtomicStack<Finding>,
    /// Whether the built-in comptime patch library (`crate::comptime_patch`: `serde_derive`,
    /// `bytemuck_derive`, `thiserror-impl`, `derive_more`, `strum_macros`, `paste`) is consulted:
    /// the caller's choice ([`ProcMacrosOpts::comptime_patch`]), never read from the environment.
    comptime_patch: ComptimePatch,
    /// Calls of patched macros by the route the patch's predicate chose
    /// ([`crate::comptime_patch::ComptimePatchStats`]).
    patch_hits: AtomicU64,
    patch_declined: AtomicU64,
    patch_bugs: AtomicU64,
    patch_elided_crates: AtomicU64,
    /// Each package a call was expanded in, with its crate name's results and its own
    /// verdicts on them: keyed by the package's address, which a slot keeps alive, so a
    /// package is found lock-free by identity with no hash of it a call.
    slots: AtomicList<Arc<CrateSlot>>,
    /// Each crate name's results as this command found them, with the rows it ran
    /// ([`crate::record::table`]): one for every package of that name
    /// (two packages with a table each would each write it, the second without the first's
    /// rows).
    tables: AtomicList<Arc<CrateResults>>,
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

/// Whether a hook consults the built-in comptime patch library ([`crate::comptime_patch`]) before
/// a patched macro's real module: a choice every caller states ([`ProcMacrosOpts`], rule 83).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ComptimePatch {
    /// A patched macro's call goes to the patch's predicate first ([`crate::comptime_patch::route`]).
    On,
    /// Every call is the real macro's: its module runs it, or the call is refused.
    Off,
}

/// What a [`ProcMacros`] is made from: the runtime and record store every worker shares, the
/// limits of one run, and whether the comptime patch is consulted.
pub struct ProcMacrosOpts<'r> {
    pub runtime: &'r Runtime,
    pub store: &'r DirStore,
    pub limits: Limits,
    pub comptime_patch: ComptimePatch,
}

impl<'r> ProcMacros<'r> {
    pub fn new(opts: ProcMacrosOpts<'r>) -> ProcMacros<'r> {
        let ProcMacrosOpts { runtime, store, limits, comptime_patch } = opts;
        let shared = runtime.heap().shared();
        ProcMacros {
            runtime,
            store,
            limits,
            crates: shared_guard(blaze_own::cap::Vec::new(), shared),
            findings: AtomicStack::new(shared),
            comptime_patch,
            patch_hits: AtomicU64::new(0),
            patch_declined: AtomicU64::new(0),
            patch_bugs: AtomicU64::new(0),
            patch_elided_crates: AtomicU64::new(0),
            slots: AtomicList::new(shared),
            tables: AtomicList::new(shared),
        }
    }

    /// Whether this hook consults the built-in comptime patch library.
    pub fn comptime_patch(&self) -> ComptimePatch {
        self.comptime_patch
    }

    /// Whether the patch is on and holds a patch for `kind` `name` of `macro_crate`.
    fn patched(&self, macro_crate: &MacroCrate, kind: ProcKind, name: &str) -> bool {
        macro_crate.provenance.admitted(self.comptime_patch)
            && crate::comptime_patch::has_patch(&macro_crate.label, kind, name)
    }

    /// Calls of patched macros by the route the patch's predicate chose.
    pub fn comptime_patch_stats(&self) -> crate::comptime_patch::ComptimePatchStats {
        crate::comptime_patch::ComptimePatchStats {
            hits: self.patch_hits.load(Ordering::Relaxed),
            declined: self.patch_declined.load(Ordering::Relaxed),
            bugs: self.patch_bugs.load(Ordering::Relaxed),
            elided_crates: self.patch_elided_crates.load(Ordering::Relaxed),
        }
    }

    /// The results filed under the crate name `krate`: opened at the name's first call (one
    /// read of its table, proved once), shared after.
    fn results(&self, krate: blaze_ids::ContentId) -> Result<Arc<CrateResults>, RecordError> {
        if let Some(results) = self.tables.find(|it| it.krate() == krate) {
            // clone: the table, a refcount.
            return Ok(Arc::clone(results));
        }
        // Opened lock-free: another worker's calls do not wait on this crate's read.
        let made = Arc::new(table::open(self.store, krate, self.runtime.heap().shared())?);
        let (kept, _) = self.tables.insert_if_absent(made, |a, b| a.krate() == b.krate());
        // clone: the table, a refcount.
        Ok(Arc::clone(kept))
    }

    /// The results of the crate `package` is: opened at the package's first call (one read
    /// of the crate's table, proved once), found by the package's identity after.
    fn slot(&self, package: &Arc<Package>) -> Result<Arc<CrateSlot>, RecordError> {
        let address = |slot: &Arc<CrateSlot>| Arc::as_ptr(&slot.package);
        let wanted = Arc::as_ptr(package);
        if let Some(slot) = self.slots.find(|slot| address(slot) == wanted) {
            // clone: the slot, a refcount.
            return Ok(Arc::clone(slot));
        }
        let results = self.results(table::crate_name(package))?;
        let verdicts = Verdicts::of(&results);
        // clone: the package, a refcount the slot holds so its address stays this package's.
        let made = Arc::new(CrateSlot { package: Arc::clone(package), results, verdicts });
        let (kept, _) = self.slots.insert_if_absent(made, |a, b| address(a) == address(b));
        Ok(Arc::clone(kept))
    }

    /// Writes the results table of every crate this command ran a new call in: each whole,
    /// under a temporary name, renamed onto the crate's. A driver calls it when its crates
    /// are expanded (and may again: a crate with nothing new since is not written).
    pub fn keep_all(&self) -> Result<KeptAll, RecordError> {
        let mut mark = self.runtime.parts().start();
        let mut kept = KeptAll::default();
        // Group once instead of scanning all packages again for every table.
        let alloc = self.runtime.heap().alloc();
        let no_room = |base, cause| RecordError::NoRoom { base, cause };
        let mut slots = with alloc = alloc { Scratch::new() };
        for slot in self.slots.iter() {
            (with alloc = alloc { slots.try_push(slot) })
                .map_err(|failure| no_room(slot.results.krate(), failure.why))?;
        }
        // Visit tables by crate identity so the first write failure is independent
        // of allocation addresses and which worker registered its package first.
        slots.as_mut_slice().sort_unstable_by_key(|slot| slot.results.krate().0);
        let mut verdicts = with alloc = alloc { Scratch::new() };
        let mut remaining = slots.as_slice().iter().peekable();
        while let Some(first) = remaining.next() {
            let results = &first.results;
            verdicts.clear();
            (with alloc = alloc { verdicts.try_push(&first.verdicts) })
                .map_err(|failure| no_room(results.krate(), failure.why))?;
            while let Some(slot) = remaining.next_if(|slot| Arc::ptr_eq(&slot.results, results)) {
                (with alloc = alloc { verdicts.try_push(&slot.verdicts) })
                    .map_err(|failure| no_room(results.krate(), failure.why))?;
            }
            if let Kept::Written { rows, bytes } = results.keep(self.store, verdicts.as_slice())? {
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
        self.add_crate_in(None, key, name, version, module, PatchProvenance::Unverified);
    }

    /// Registers synthetic exports after the caller has checked consumer coverage or,
    /// for the identity attribute, verified the complete package against the audited archive.
    pub fn add_elided_crate(&mut self, key: CrateItemKey, name: &str, version: &str) -> bool {
        // A bare label (including after trimming an empty version) can list
        // candidate exports for discovery, but cannot prove a release.
        if crate::patches::proc_macro_version_entry(name, version).is_none() {
            return false;
        }
        let label = format!("{name} {version}");
        let Some(exports) = crate::comptime_patch::patched_module_exports(&label, self.runtime.heap().shared()) else {
            return false;
        };
        let provenance = PatchProvenance::Elided(exports);
        if !provenance.admitted(self.comptime_patch) {
            return false;
        }
        let missing = ModuleError::Missing {
            name: name.to_owned(),
            version: version.to_owned(),
            key: String::from("elided by comptime patch"),
        };
        self.add_crate_in(None, key, name, version, Err(missing), provenance);
        self.patch_elided_crates.fetch_add(1, Ordering::Relaxed);
        true
    }

    /// Registers a macro crate backed by `store` so that if its module is initially `Missing`
    /// (because a `MacroModule` task is still self-compiling it on demand in the same command),
    /// the first consumer call after `MacroModule` finishes picks up the published module cleanly.
    pub fn add_crate_from_store(&mut self, store: &Path, key: CrateItemKey, name: &str, version: &str, module: Result<ModuleRecord, ModuleError>) {
        self.add_crate_in(Some(store.to_path_buf()), key, name, version, module, PatchProvenance::Unverified);
    }

    fn add_crate_in(&mut self, module_store: Option<std::path::PathBuf>, key: CrateItemKey, name: &str, version: &str, module: Result<ModuleRecord, ModuleError>, provenance: PatchProvenance) {
        let krate = MacroCrate {
            key,
            label: format!("{name} {version}"),
            module,
            provenance,
            module_store,
            published: AtomicList::new(self.runtime.heap().shared()),
            reported: AtomicBool::new(false),
            loaded: PublishOnce::new(),
        };
        with alloc = self.crates.1.local() {
            self.crates.0.push(krate);
        }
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
        let id = crate::module::CrateId {
            name: reached.name,
            version: reached.version,
            source: reached.source,
            deps: &deps,
            features: reached.features,
            compiler: reached.compiler,
        };
        let key = crate_key(&crate::module::module_key(&id));
        match crate::module::read_module(store, &id) {
            Err(e) if !matches!(e, ModuleError::Missing { .. }) => Err(named(AddWhy::Module(e))),
            module => {
                self.add_crate_in(Some(store.to_path_buf()), key, reached.name, reached.version, module, PatchProvenance::reached(locked, reached));
                Ok(key)
            }
        }
    }

    /// The macros `key`'s module exports:
    /// - `Ok(Some(macros))` for a registered module or a crate with synthetic patch exports,
    /// - `Ok(None)` when `key` is not registered with this runner,
    /// - `Err(error)` when `key` is registered but its module is missing or unreadable (never
    ///   silently collapsed to `Ok(None)`, rule 3).
    pub fn exports(&self, key: CrateItemKey) -> Result<Option<&[Exported]>, &ModuleError> {
        let Some(krate) = self.crates.0.iter().find(|it| it.key == key) else {
            return Ok(None);
        };
        match krate.resolve_module() {
            Ok(module) => Ok(Some(module.macros.as_slice())),
            Err(error @ ModuleError::Missing { .. }) => match &krate.provenance {
                PatchProvenance::Elided(exports) => Ok(Some(exports.0.as_slice())),
                PatchProvenance::VerifiedRegistry | PatchProvenance::Unverified => Err(error),
            },
            Err(error) => Err(error),
        }
    }

    /// Each registered crate: its key, `name version`, and whether it has a module.
    pub fn crates(&self) -> impl Iterator<Item = (CrateItemKey, &str, bool)> {
        self.crates.0.iter().map(|it| (it.key, it.label.as_str(), it.resolve_module().is_ok()))
    }

    /// The findings so far, taken, with the compiled records the runtime refused.
    pub fn take_findings(&self) -> Vec<Finding> {
        let alloc = self.runtime.heap().alloc();
        let mut findings = with alloc = alloc { Scratch::new() };
        let keyed = |finding: Finding| (finding.to_string(), finding);
        self.findings.drain_into(|finding| with alloc = alloc { findings.push(keyed(finding)) });
        for finding in self.runtime.take_findings() {
            with alloc = alloc { findings.push(keyed(Finding::Compiled(finding))); }
        }
        // Consumers report the first finding per kind. Worker completion order
        // must not decide which diagnostic is shown.
        findings.sort_unstable_by(|a, b| b.0.cmp(&a.0));
        let mut result = Vec::with_capacity(findings.len());
        while let Some((_, finding)) = findings.pop() {
            result.push(finding);
        }
        result
    }

    /// Every registered crate's module loaded on `workers` threads before any expansion
    /// starts ([`Runtime::load_all`]), so no call waits on a compile. A module that does not
    /// load is reported once, as its first call would. Gives how many modules were compiled
    /// (the rest came from their compiled records).
    pub fn load_all(&self, workers: usize) -> Result<u64, RuntimeError> {
        let mut modules = with alloc = self.runtime.heap().alloc() { blaze_expand::GuardedVec::empty() };
        for krate in self.crates.0.iter() {
            if let Ok(module) = &krate.module {
                modules.push(module);
            }
        }
        if modules.is_empty() {
            return Ok(0);
        }
        let before = self.runtime.compiles();
        let with = self.crates.0.iter().filter(|it| it.module.is_ok());
        for (macro_crate, loaded) in with.zip(self.runtime.load_all(&modules, workers)?) {
            if let Err(error) = loaded {
                if !macro_crate.reported.swap(true, Ordering::Relaxed) {
                    self.report(Finding::Unloadable { krate: macro_crate.label.clone(), error });
                }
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
        self.findings.push(finding);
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
        let Some(macro_crate) = self.crates.0.iter().find(|it| it.key == krate) else { return Some(Finding::UnknownCrate { krate }) };
        let name = def.proc_name().unwrap_or("");
        let module = match macro_crate.resolve_module() {
            Ok(module) => module,
            Err(error) => {
                if matches!(error, ModuleError::Missing { .. }) && self.patched(macro_crate, kind, name) {
                    return None;
                }
                let (name, version) = macro_crate.label.split_once(' ').unwrap_or((&macro_crate.label, ""));
                return Some(Finding::MissingModule { name: name.to_owned(), version: version.to_owned(), why: error.to_string() });
            }
        };
        if module.find(kind, name).is_none() {
            return Some(Finding::NoSuchMacro { krate: macro_crate.label.clone(), name: name.to_owned(), kind });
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
        CallError::check_kind(kind, call).map_err(|error| RunRefused {
            host: error.host_error(),
            call: Some(error),
        })?;
        let Some(macro_crate) = self.crates.0.iter().find(|it| it.key == krate) else {
            self.report(Finding::UnknownCrate { krate });
            return Err(refused);
        };
        let name = def.proc_name().unwrap_or("");
        let module = match macro_crate.resolve_module() {
            Ok(module) => module,
            Err(error) => {
                // The comptime patch: patched crates (`serde_derive`, `bytemuck_derive`,
                // `thiserror-impl`, `derive_more`, `strum_macros`, `paste`) expand in-process
                // even when no wasm module has been compiled.
                if matches!(error, ModuleError::Missing { .. }) && self.patched(macro_crate, kind, name) {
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
        // the real macro (its record, or its wasm module) runs it. Accepted and then failed:
        // the call fails as a patch bug; the real macro is not run after it (rule 3).
        if self.patched(macro_crate, kind, &export.name) {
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
        // The runtime chooses the execution tier at load. A confinement failure ends
        // this call without retrying the module in process.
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

    fn blaze_edition(&self) -> Option<BlazeEdition> {
        self.inner.blaze_edition()
    }

    fn allows_library_macros(&self, krate: CrateItemKey) -> bool {
        self.inner.allows_library_macros(krate)
    }

    fn cfg_version_enabled(&self) -> bool {
        self.inner.cfg_version_enabled()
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

#[cfg(test)]
mod exports_tests {
    use crate::TestValue as _;
    #[test]
    fn exports_distinguishes_loaded_empty_from_missing_or_unregistered() {
        use std::path::PathBuf;

        use blaze_expand::ProcKind;
        use blaze_id::{ContentId, CrateItemKey};

        use crate::host::{Limits, Runtime};
        use crate::module::{Exported, ModuleError, ModuleRecord};
        use crate::record::DirStore;

        let heap = blaze_own::testing::heap();
        let runtime = Runtime::new(heap).required("runtime");
        let sim_io = bstd::io::Io::sim(1);
        let sim_root = sim_io.need_fs().required("sim fs").root();
        let store = DirStore::expansions(sim_io.spawner(), sim_io.boot().ok(), &sim_root);
        let mut procs = super::ProcMacros::new(super::ProcMacrosOpts { runtime: &runtime, store: &store, limits: Limits::STANDARD, comptime_patch: super::ComptimePatch::Off });

        let key_with = CrateItemKey(ContentId([1; 32]));
        let key_empty = CrateItemKey(ContentId([2; 32]));
        let key_missing = CrateItemKey(ContentId([3; 32]));
        let key_unknown = CrateItemKey(ContentId([4; 32]));

        let mk = |name: &str, macros| ModuleRecord {
            key: "k".into(),
            name: name.into(),
            version: "0.1.0".into(),
            wasm_sha256: "00".into(),
            macros,
            decls: "_DECLS".into(),
            dir: PathBuf::new(),
            compiled: PathBuf::new(),
        };
        let exported = vec![Exported { index: 0, kind: ProcKind::Derive, name: "Template".into(), helpers: vec!["template".into()] }];
        procs.add_crate(key_with, "askama_macros", "0.15.6", Ok(mk("askama_macros", exported.clone())));
        procs.add_crate(key_empty, "empty_macros", "0.1.0", Ok(mk("empty_macros", [].into())));
        procs.add_crate(
            key_missing,
            "missing_macros",
            "0.1.0",
            Err(ModuleError::Missing { name: "missing_macros".into(), version: "0.1.0".into(), key: "missing".into() }),
        );

        assert!(matches!(procs.exports(key_with), Ok(Some(macros)) if macros == exported.as_slice()));
        assert!(matches!(procs.exports(key_empty), Ok(Some(macros)) if macros.is_empty()));
        assert!(
            matches!(procs.exports(key_missing), Err(ModuleError::Missing { .. })),
            "missing registered module must return Err(ModuleError::Missing), not Ok(None)"
        );
        assert!(matches!(procs.exports(key_unknown), Ok(None)));
    }
}
