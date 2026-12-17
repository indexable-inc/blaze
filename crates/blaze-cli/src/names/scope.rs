//! One crate's names resolved on a pool worker ([`resolve`]) from a [`ScopeJob`] the engine's
//! names stage makes (engine_names.rs). A job shares RECORD BYTES and read-only views only: its
//! dependencies' exports records ([`DepExports`], read in place), the packs' views and the
//! corrections, the crate's environment lent to be copied ([`EnvLent`]). The worker reads the
//! checkout files the crate names itself ([`JobTexts`]), compiles the macros it calls and holds
//! everything it makes in its own task frame, freed when the task ends; what it returns is the
//! crate's record, owned.
//!
//! A crate's record is a function of its job: the same bytes whichever worker or order made it
//! (rule 25).

use core::alloc::{AllocError, Allocator, Layout};
use core::cell::{RefCell, UnsafeCell};
use core::ptr::NonNull;
use core::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::alloc::Global;
use std::string::String;

use blaze_drive::Input;
use blaze_fetch::pack::PackView;
use blaze_id::CrateItemKey;
use blaze_own::{Alloc, Bump, BumpAlloc, Erased, Headed, Header, Share};
use blaze_scope::crate_env::EnvLent;
use blaze_scope::body_scope::BlocksTally;
use blaze_scope::crate_scope::{CrateScopeError, resolve_crate_verified_with};
use blaze_scope::graph::Sysroot;
use blaze_scope::prepares::Prepares;
use blaze_scope::resolve::{CrateInput, Found, ProcExport, ProcUnusable, ResolveOpts, SourceTexts, Unread};
use blaze_scope::scope_record::Verified;
use blaze_scope::task::Par;
use bstd::cx::Cx;
use bstd::fs::{Dir, ReadWrite};
use bstd::mem::{Frame, Tag};

use super::{OUT_DOMAIN, Resolved, scope_record, sections, slot_of};
use crate::CliError;
use crate::engine_names::{NamesOracle, OracleCrate, OracleLinks};
use crate::engine_records::ReadError;
use crate::job_texts::JobTexts;
use crate::store::Store;
use crate::work::Made;

/// The most one crate's resolution holds, its task frame and that frame's children together
/// (docs/plan/design/bounds-have-parents.md): committed as used, never reserved. Derived
/// from the four 4 GiB bounds that sat side by side until 2026-11-27 (the task frame, the macro
/// calls' scratch, the cell solver's scratch, the parallel arena): their sum, now one bound the
/// children are shares of ([`CALL_SHARE`], [`SOLVE_SHARE`], [`PAR_SHARE`]), each still 4 GiB.
/// Past it the task fails alone, naming the allocator that filled (rule 20).
pub(crate) const SCOPE_FRAME: usize = 16 << 30;

/// The macro calls' scratch's share of the crate's task frame ([`resolve_with_prepares`]): a
/// quarter, the 4 GiB it had as a bound of its own.
const CALL_SHARE: blaze_mem::bound::Share = blaze_mem::bound::Share::Fraction { num: 1, den: 4 };

/// The cell solver's scratch's share of the crate's task frame: a quarter, as the call scratch.
const SOLVE_SHARE: blaze_mem::bound::Share = blaze_mem::bound::Share::Fraction { num: 1, den: 4 };

/// The most a round's crate scope jobs hold together (their dependencies' exports records,
/// each once a round): reserved, committed as used, reset when the round's scope has joined.
pub(crate) const SCOPE_JOBS: usize = 4 << 30;

/// Read-only inputs assembled by the engine Names worker or by the legacy check coordinator.
pub(crate) struct ScopeJob<'j> {
    /// The requested width of this job's file outline scope.
    pub(crate) workers: core::num::NonZeroU32,
    /// Where the crate's findings are kept: they leave the worker with its result, so the
    /// request's shared heap, named (never a conjured one).
    pub(crate) kept: blaze_own::SharedAlloc<'static>,
    /// The crate's index in the world (its texts' `krate`).
    pub(crate) at: usize,
    /// Whether this crate belongs to a workspace member (only workspace members emit user-facing
    /// unresolved-path, missing-module, failed-call, include-outside, and test-mark findings).
    pub(crate) member: bool,
    /// Its input, its dependencies renumbered to `deps`' order.
    pub(crate) input: CrateInput<'j>,
    /// The exports record of each crate it reads, in its local order, each checked once where
    /// its bytes entered the command (engine_names.rs `checked`, rule 74): the job opens each in
    /// O(1) and checks none again.
    pub(crate) deps: &'j [Verified<'j>],
    pub(crate) sysroot: Sysroot,
    pub(crate) packs: crate::job_texts::Packs<'j>,
    pub(crate) outlined: Option<&'j [crate::engine_tasks::Outlined<'j>]>,
    pub(crate) corrected: &'j [(u32, &'j str, &'j str)],
    pub(crate) env: Option<EnvLent<'j, 'j>>,
    /// The command's proc-macro runner (`Names::procs`).
    pub(crate) procs: Option<&'j crate::proc_runner::ProcRunner<'static>>,
    /// `--names-oracle` (engine_names.rs [`NamesOracle`]): the crate's cells decided twice and
    /// compared; the clock the check is timed by.
    pub(crate) oracle: NamesOracle,
    pub(crate) clock: &'j bstd::clock::Clock,
    /// Status board for reporting live proc-macro expansion activity.
    pub(crate) board: Option<&'j crate::engine_status::Board<'j>>,
    /// D189 block-scope strategy (`BlockScopes::Bodies` for safe pure-Rust workspace members
    /// so `HeldBodiesRecord`, `TreeRecord`, and `MacroEffect` items emit from one resolve pass).
    pub(crate) block_scopes: blaze_scope::surface::BlockScopes,
}

/// How a `CrateScope` job reads each dependency's exports section (rule 78: one seam). The
/// engine's names stage reads them in place through the request's one reader
/// (engine_records.rs `EngineRecords::exports`, engine_names.rs), so a wave's frame holds no
/// dependency's bytes. `krate` names the dependency for the names tests' watch (sections.rs
/// `watch`).
pub(crate) trait DepExports<'j, 's> {
    fn exports(&mut self, cx: &Cx, store: &mut dyn Store<'s>, input: &Input, krate: &str, frame: &'j Frame, alloc: Alloc<'j>) -> Result<&'j [u8], ReadError>;
}

/// A crate's resolution as its job made it, owned: what the engine's names stage files.
pub(crate) enum Resolution {
    /// Resolved (or failed, its failure filed in `resolved`); `ok`: the resolution itself
    /// succeeded; `unresolved`: its unresolved paths; `oracle`: under `--names-oracle`, the
    /// comparison its check reported (`None` when none did); `d189`: when solved with
    /// `BlockScopes::Bodies`, the persisted D189 sidecar (`BZHB` v2, `BZMT` v5, `MacroEffect`
    /// `ItemsRecord` v21) encoded from that pass.
    Made {
        resolved: Resolved,
        ok: bool,
        unresolved: u32,
        oracle: Option<OracleCrate>,
        d189: Option<crate::engine_names::D189Sidecar>,
    },
    /// It needs these crates' records first.
    Need(std::vec::Vec<CrateItemKey, Global>),
    /// A planned source changed before the worker read it. Publish no answer.
    Stale(String),
    /// Its solve panicked (its message went to the error stream): it fails alone (rule 20) as
    /// a panic, which stands on no reads (engine_scripts.rs `stands_on_reads`), never filed as
    /// its answer. `words` name the allocator that refused when one did (the crate's parallel
    /// arena, [`ArenaFull`], or its task frame), read at the source; `used`: its task frame's
    /// committed bytes.
    Panicked { used: u64, words: String },
}

/// Which of the sysroot crates `all` (core, alloc, std, proc_macro, bstd, by world index) the
/// crate at `at`, whose own dependencies are `own`, is given. A toolchain crate (`toolchain`):
/// those its shelf row names, which are its edges (the cutter writes the sysroot crates a root
/// names as real dependencies: blaze_toolchain::implied), read here and nowhere else. A crate of
/// the program: every one the world holds (which `std` it names is its `Implicit`'s; what its
/// root's `#![no_std]` drops is blaze-scope graph.rs `externs`'). Never the crate itself.
pub(crate) fn sysroot_given(toolchain: bool, at: usize, all: [Option<usize>; 5], own: &[(&str, usize)]) -> [bool; 5] {
    let mut given = [false; 5];
    for (slot, s) in given.iter_mut().zip(all) {
        let Some(s) = s else { continue };
        *slot = s != at && (!toolchain || own.iter().any(|(_, d)| *d == s));
    }
    given
}

/// Virtual address-space reservation for the stage-wide shared [`SharedPrepares`] arena
/// (commits 0 bytes until declarative macros are prepared; freed in bulk on drop, rule 70).
const PREPARES_RESERVE: usize = 2 << 30;

/// The crate's parallel arena's share of its task frame ([`resolve_metered`]'s `par_arena`): the
/// thread-safe part of the crate task's memory, holding what parallel workers make that outlives
/// one call (`lower_modules`, `Cells::scope`, every wave-batched expansion's text, tokens,
/// places, outline and lowered items). It is never reset within the crate, so it holds the SUM
/// of the crate's parallel expansions, which the serial path keeps in the task frame itself:
/// derived from that, its share is a quarter of [`SCOPE_FRAME`], the 4 GiB the task frame had
/// alone before its bound held its children. (It was a hidden 1 GiB beside the frame until
/// 2026-11-27: `objc2-foundation 0.3.2`'s `extern_methods!` expansions filled it and nine
/// workers panicked at once on requests under 2 KB, naming neither the arena nor its bound.)
/// A `blaze_mem::Root` never grows past its reservation, so filling it fails the crate, naming
/// this arena, its share and its parent ([`ArenaFull`]); reserving commits nothing.
const PAR_SHARE: blaze_mem::bound::Share = blaze_mem::bound::Share::Fraction { num: 1, den: 4 };

/// The name the crate's parallel arena goes by in a `Full`.
const PAR_ARENA_NAME: &str = "names: a crate's parallel arena (names/scope.rs `PAR_SHARE`)";

/// The crate's parallel arena ([`PAR_SHARE`]) refused an allocation: `full` is its own account
/// (its name, its share, what it held and wanted, the task frame it is a share of). Which macro
/// call asked last is not named on purpose: the arena holds the sum of the crate's parallel
/// expansions, so the call that tipped it is no more the cause than any other.
struct ArenaFull<'n> {
    crate_name: &'n str,
    full: blaze_own::alloc_ref::Full,
}

impl ArenaFull<'_> {
    /// The crate's failure words (the record's `failed`).
    fn words(&self) -> String {
        let ArenaFull { crate_name, full } = self;
        std::format!(
            "crate `{crate_name}`: resolving its names, {full}; \
             it holds every macro expansion the crate's parallel workers made, so the crate's expansions together outgrew the arena's share of the task's bound"
        )
    }
}

/// Committed byte ceiling kept in a worker's reusable `FilePar::map` scratch frame between items
/// after `reset()` (trims spike expansions back without churning normal items).
const PAR_CALL_SCRATCH_KEEP: usize = 16 << 20;

std::thread_local! {
    /// Worker-local reusable scratch `Frame` for `FilePar::map` macro calls (lazily reserved on
    /// first `call_scratch` in the worker, reset between items, trimmed and dropped on helper exit).
    static PAR_MAP_SCRATCH: RefCell<Option<Frame>> = const { RefCell::new(None) };
    /// Active nesting depth of `ParMapScratchGuard` on this thread so only the outermost exit
    /// trims and releases the worker-local frame.
    static PAR_MAP_SCRATCH_DEPTH: core::cell::Cell<usize> = const { core::cell::Cell::new(0) };
}

/// RAII guard for one worker participating in `FilePar::map`: releases and trims the
/// worker-local `PAR_MAP_SCRATCH` frame when the outermost parallel map scope exits (including
/// unwind paths, rule 20, rule 70).
struct ParMapScratchGuard;

impl ParMapScratchGuard {
    fn enter() -> Self {
        PAR_MAP_SCRATCH_DEPTH.with(|depth| depth.set(depth.get().saturating_add(1)));
        Self
    }
}

impl Drop for ParMapScratchGuard {
    fn drop(&mut self) {
        let remaining = PAR_MAP_SCRATCH_DEPTH.with(|depth| {
            let next = depth.get().saturating_sub(1);
            depth.set(next);
            next
        });
        if remaining == 0 {
            let frame = PAR_MAP_SCRATCH.with(|slot| slot.try_borrow_mut().ok().and_then(|mut opt| opt.take()));
            if let Some(mut frame) = frame {
                frame.reset();
                if frame.committed() > 0 {
                    frame.trim(0);
                }
            }
        }
    }
}

/// Stage-scoped compiled declarative macro cache (`Prepares`) and optional Wave-0 pre-parsed ZIR
/// outline cache (`PreparsedOutlines`), shared across all crates in one `Names` stage so
/// `core`/`std`/`serde`/`cfg_if!` macros and source outlines are built once per build and freed
/// cleanly when the stage finishes (rule 70).
pub(crate) struct SharedPrepares {
    inner: blaze_scope::resolve::SharedPrepares<bstd::mem::SharedBump>,
    outlines: Option<crate::engine_names::engine_outlines::PreparsedOutlines>,
}

impl SharedPrepares {
    pub(crate) fn with_outlines(
        kept: blaze_own::SharedAlloc<'static>,
        outlines: crate::engine_names::engine_outlines::PreparsedOutlines,
    ) -> Result<Self, blaze_mem::MemError> {
        let bump = bstd::mem::SharedBump::new(PREPARES_RESERVE, Tag::Expand)?;
        Ok(Self {
            inner: blaze_scope::resolve::SharedPrepares::new(bump, kept),
            outlines: Some(outlines),
        })
    }

    pub(crate) fn share(&self) -> Self {
        Self {
            inner: self.inner.share(),
            outlines: self.outlines.as_ref().map(crate::engine_names::engine_outlines::PreparsedOutlines::share),
        }
    }

    pub(crate) fn outlines(&self) -> Option<&crate::engine_names::engine_outlines::PreparsedOutlines> {
        self.outlines.as_ref()
    }

    fn prepares(&self) -> &Prepares<'static> {
        self.inner.prepares()
    }
}

const _: fn() = || {
    fn assert_send_sync<T: Send + Sync>() {}
    assert_send_sync::<SharedPrepares>();
};

/// Thin wrapper over `&JobTexts<'n>` adding warmed, thread-safe `par_proc_macro` execution for
/// wave-batched parallel macro expansion while preserving 100% identical serial `SourceTexts`
/// behavior on the main thread.
struct ParTexts<'t, 'n> {
    inner: &'t JobTexts<'n>,
    warmed: AtomicBool,
}

impl<'t, 'n> ParTexts<'t, 'n> {
    fn new(inner: &'t JobTexts<'n>) -> Self {
        Self { inner, warmed: AtomicBool::new(false) }
    }
}

impl<'t, 'n> SourceTexts<'n> for ParTexts<'t, 'n> {
    fn read(&self, krate: usize, path: &str) -> Option<&'n str> {
        self.inner.read(krate, path)
    }

    fn source(&self, krate: usize, path: &str) -> Found<&'n str, Unread<'n>> {
        self.inner.source(krate, path)
    }

    fn read_data(&self, krate: usize, from: &str, path: &str) -> Option<&'n [u8]> {
        self.inner.read_data(krate, from, path)
    }

    fn source_data(&self, krate: usize, from: &str, path: &str) -> Found<&'n [u8], Unread<'n>> {
        self.inner.source_data(krate, from, path)
    }

    fn left_package(&self, krate: usize, left: blaze_scope::include_place::LeftPackage<'_>) {
        self.inner.left_package(krate, left);
    }

    fn proc_macro_key(&self, krate: usize) -> Option<CrateItemKey> {
        self.inner.proc_macro_key(krate)
    }

    fn proc_exports(&self, krate: usize) -> Result<Option<&'n [ProcExport<'n>]>, &'n str> {
        self.inner.proc_exports(krate)
    }

    fn run_proc_macro<'b>(
        &self,
        krate: usize,
        def: &blaze_expand::MacroDefinition<'_>,
        call: blaze_expand::ProcCall<'_>,
        alloc: Alloc<'b>,
    ) -> Result<blaze_expand::Produced<'b>, blaze_expand::HostError> {
        self.inner.run_proc_macro(krate, def, call, alloc)
    }

    fn proc_macro_unusable(&self, krate: usize, def: &blaze_expand::MacroDefinition<'_>) -> Option<ProcUnusable<'n>> {
        self.inner.proc_macro_unusable(krate, def)
    }

    fn crate_env(&self, krate: usize) -> Option<&blaze_scope::crate_env::CrateEnv<'n>> {
        self.inner.crate_env(krate)
    }

    fn attr_plant(&self) -> blaze_scope::resolve::AttrPlant {
        self.inner.attr_plant()
    }

    fn attr_order(&self) -> blaze_scope::resolve::AttrOrder {
        self.inner.attr_order()
    }

    fn reach_plant(&self) -> blaze_scope::resolve::ReachPlant {
        self.inner.reach_plant()
    }

    fn prepare_par_proc(&self, krate: usize, def: &blaze_expand::MacroDefinition<'_>) {
        if self.warmed.load(Ordering::Acquire) {
            return;
        }
        let crate::job_texts::Procs::Made(procs) = self.inner.procs else { return };
        if !matches!(self.inner.packs, crate::job_texts::Packs::Open(_) | crate::job_texts::Packs::SyncLazy(_, _)) {
            return;
        }
        if let Some(&(_, world_at, _)) = self.inner.callers.iter().find(|&&(k, _, _)| k == krate) {
            // Warm the caller on the main thread before workers can touch it.
            let _ = procs.unusable(self.inner.cx, self.inner.packs, world_at, def);
            self.warmed.store(true, Ordering::Release);
        }
    }

    fn par_proc_macro<'b>(
        &self,
        krate: usize,
        def: &blaze_expand::MacroDefinition<'_>,
        call: blaze_expand::ProcCall<'_>,
        alloc: Alloc<'b>,
    ) -> Option<Result<blaze_expand::Produced<'b>, blaze_expand::HostError>> {
        if !self.warmed.load(Ordering::Acquire) {
            return None;
        }
        let crate::job_texts::Procs::Made(procs) = self.inner.procs else {
            return None;
        };
        if !matches!(self.inner.packs, crate::job_texts::Packs::Open(_) | crate::job_texts::Packs::SyncLazy(_, _)) {
            return None;
        }
        let &(_, world_at, edition) = self.inner.callers.iter().find(|&&(k, _, _)| k == krate)?;
        procs.run(self.inner.cx, self.inner.packs, world_at, edition, def, call, alloc).ok().map(Ok)
    }
}

/// The crate resolved, on whichever thread runs it, in `frame` (a pool task's own): its record
/// and read lists, owned, and what its frame held by the stretch of the solve that took it
/// ([`super::metered`]). Reads nothing but `job` and the checkout files the crate names.
pub(crate) fn resolve(cx: &Cx, root: &Dir<ReadWrite>, job: &ScopeJob<'_>, frame: &Frame) -> (Resolution, super::metered::ScopeBytes) {
    resolve_with_prepares(cx, root, job, None, frame)
}

/// [`resolve`] sharing a stage-wide [`SharedPrepares`] across all crates in the `Names` stage
/// so declarative macros from `core`/`std`/dependencies are compiled once per build.
pub(crate) fn resolve_with_prepares(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    job: &ScopeJob<'_>,
    prepares: Option<&SharedPrepares>,
    frame: &Frame,
) -> (Resolution, super::metered::ScopeBytes) {
    let failed_with = |words| failed_scope(words, job.kept);
    // Each macro call's working memory (blaze-scope task/fill.rs `Par::call_scratch`) and the
    // cell solver's: children of the crate's frame, each a share of its bound
    // (bounds-have-parents.md), rolled back after each use and dropped with this resolve (blocks
    // back to the chunk cache, shares back to the frame). A share the frame cannot give fails
    // this crate, naming the frame and the child (rules 3, 19), never a solve without it. Each
    // `Lease` is declared before `metered`, which holds the frames, so it drops after them.
    let call_opts = blaze_mem::ChildOpts { name: "names: a crate's macro calls' scratch (names/scope.rs `CALL_SHARE`)", share: CALL_SHARE };
    let (_call_share, scratch) = match frame.child(call_opts, Tag::Expand) {
        Ok(child) => child.split(),
        Err(error) => return (failed_with(std::format!("crate `{}`: its macro calls' scratch, a quarter of its task frame's {} bytes, could not be had: {error}", job.input.name, frame.reserved())), super::metered::ScopeBytes::default()),
    };
    let solve_opts = blaze_mem::ChildOpts { name: "names: a crate's cell solver's scratch (names/scope.rs `SOLVE_SHARE`)", share: SOLVE_SHARE };
    let (_solve_share, solve_scratch) = match frame.child(solve_opts, Tag::Nameres) {
        Ok(child) => child.split(),
        Err(error) => return (failed_with(std::format!("crate `{}`: its cell solver's scratch, a quarter of its task frame's {} bytes, could not be had: {error}", job.input.name, frame.reserved())), super::metered::ScopeBytes::default()),
    };
    let metered = super::metered::Metered::new(frame, scratch, solve_scratch, super::metered::CallScratch::Reset);
    let resolution = resolve_metered(cx, root, job, prepares, frame, &metered);
    let of = crate::phases::byte_rows::Label::of(format_args!("{}", job.input.name));
    (resolution, metered.finish(of))
}

/// Only a file outline's input text and edition cross this seam. The generic module lowerer
/// and the expansion fixpoint borrow the crate frame and its metering state on this worker.
struct FilePar<'p> {
    cx: &'p Cx,
    meter: &'p super::metered::Metered<'p>,
    heap: blaze_own::SharedAlloc<'static>,
    workers: core::num::NonZeroU32,
    /// `--names-oracle`: whether D116's check runs (blaze-scope task/fill.rs
    /// `Par::decide_check`), the clock it is timed by, and what it reported, copied out of the
    /// solve's frame onto `heap`.
    oracle: NamesOracle,
    now: &'p dyn Fn() -> u64,
    seen: RefCell<Option<Seen>>,
    /// Active depth of parallel `FilePar::map` scopes; while > 0, `call_scratch` hands each
    /// worker its own chunk-cached `Frame` instead of touching the single-threaded `Metered`.
    in_par_map: AtomicUsize,
    failure: blaze_core::lock::Lock<Option<String>>,
    /// D189 block-scope strategy selected by the enclosing [`ScopeJob`].
    block_scopes: blaze_scope::surface::BlockScopes,
    /// Stage-wide Wave-0 pre-parsed ZIR outline cache (`None` outside `engine_names`).
    outlines: Option<&'p crate::engine_names::engine_outlines::PreparsedOutlines>,
}

struct ParMapGuard<'a>(&'a AtomicUsize);

impl Drop for ParMapGuard<'_> {
    fn drop(&mut self) {
        self.0.fetch_sub(1, Ordering::Release);
    }
}

/// One crate's check as D116's `DecideCheck` reported it, before its items are named by path.
struct Seen {
    cells: u64,
    differences: u64,
    waits: u64,
    hops: u64,
    examples: blaze_own::Vec<SeenDifference, blaze_own::SharedAlloc<'static>>,
    links: SeenLinks,
}

struct SeenDifference {
    module: blaze_id::ItemKey,
    ns: blaze_surface::Namespace,
    name: blaze_own::String<blaze_own::SharedAlloc<'static>>,
    layer: blaze_scope::CellLayer,
    whole: blaze_scope::CellValue,
    decided: Option<blaze_scope::CellValue>,
}

enum SeenLinks {
    NotRun,
    Agreed { modules: u64, names: u64, capped: u64 },
    /// agree.rs's first disagreement, as its `Display` says it.
    Differ(blaze_own::String<blaze_own::SharedAlloc<'static>>),
}

impl Par for FilePar<'_> {
    fn decide_check(&self) -> Option<&dyn Fn() -> u64> {
        self.oracle.on().then_some(self.now)
    }

    fn decided(&self, _krate: &str, check: &blaze_scope::DecideCheck<'_, &str>) {
        let kept = self.heap;
        let mut examples = blaze_own::Vec::with_capacity_in(check.examples.len(), kept);
        for d in check.examples.iter() {
            examples.push(SeenDifference { module: d.module, ns: d.ns, name: blaze_own::String::from_str_in(d.name, kept), layer: d.layer, whole: d.whole, decided: d.decided });
        }
        let links = match check.links() {
            None => SeenLinks::NotRun,
            Some(Ok(agreed)) => SeenLinks::Agreed { modules: agreed.modules, names: agreed.names, capped: agreed.capped },
            Some(Err(differ)) => SeenLinks::Differ(blaze_own::format_in!(kept, "{differ}")),
        };
        *self.seen.borrow_mut() = Some(Seen { cells: check.cells, differences: check.differences, waits: check.waits, hops: check.hops, examples, links });
    }

    fn decide_plant(&self) -> blaze_scope::task::DecidePlant {
        self.oracle.plant()
    }

    fn map<T, F: Fn(usize) -> T>(&self, n: usize, f: F, out: &mut blaze_scope::GuardedVec<'_, T>) {
        let par_workers = usize::try_from(self.workers.get().min(self.cx.workers())).unwrap_or(1);
        if par_workers <= 1 || n < 2 {
            self.meter.map(n, f, out);
            return;
        }
        let mut slots: blaze_own::Vec<UnsafeCell<Option<T>>, blaze_own::SharedAlloc<'static>> =
            blaze_own::Vec::with_capacity_in(n, self.heap);
        slots.resize_with(n, || UnsafeCell::new(None));
        let next = AtomicUsize::new(0);
        let denom = par_workers.saturating_mul(4).max(1);
        let stride = if n >= par_workers.saturating_mul(8) { (n / denom).clamp(1, 16) } else { 1 };
        let shared = blaze_scope::resolve::ParMapWork::new(&f, slots.as_slice(), &next, stride);
        self.in_par_map.fetch_add(1, Ordering::AcqRel);
        let guard = ParMapGuard(&self.in_par_map);
        let scope = self.cx.scope();
        scope.narrow_workers(self.workers, bstd::task::Class::Foreground);
        let helpers = par_workers.saturating_sub(1).min(n.saturating_sub(1));
        let mut jobs = blaze_own::Vec::with_capacity_in(helpers, self.heap);
        for _ in 0..helpers {
            jobs.push(scope.may_overlap("names: parallel map", 64 << 10, move |_| {
                let _scratch = ParMapScratchGuard::enter();
                shared.drain();
                Ok::<_, core::convert::Infallible>(())
            }));
        }
        {
            let _scratch = ParMapScratchGuard::enter();
            shared.drain();
        }
        // A helper that failed (a panic in its items: an arena or a frame full, a bug) left its
        // claimed slots empty. `Par::map` gives every index's value in order, so a failed helper
        // fails the crate on its own thread (rule 20), naming the helper's failure; never a
        // result list with holes that the caller zips against its requests (rule 3).
        let mut failed = None;
        for job in jobs {
            if let Err(why) = job.join(self.cx) {
                failed.get_or_insert(why);
            }
        }
        if let Err(why) = scope.join(self.cx) {
            failed.get_or_insert(why);
        }
        drop(guard);
        if let Some(why) = failed {
            self.failure.lock().get_or_insert_with(|| std::format!("names: parallel map of {n} items: a helper failed: {why}"));
        }
        out.reserve(n);
        for (idx, slot) in slots.into_iter().enumerate() {
            match slot.into_inner() {
                Some(value) => out.push(value),
                // An unwound worker left no T. The infallible Par::map contract cannot
                // return a partial vector or replay a potentially effectful call.
                None => {
                    let failure = self.failure.lock().take();
                    panic!("names: parallel map of {n} items: missing item {idx} after join: {failure:?}");
                }
            }
        }
    }

    fn stage(&self, stage: blaze_scope::task::Stage) {
        self.meter.stage(stage);
    }

    fn expand_part(&self, part: blaze_scope::task::ExpandPart, name: &str, size: usize) {
        self.meter.expand_part(part, name, size);
    }

    fn call_scratch(&self, work: &mut dyn FnMut(blaze_own::Arena<'_>)) -> blaze_scope::task::Scratch {
        if self.in_par_map.load(Ordering::Acquire) > 0 {
            // Reuse this worker's single `Frame` of the serial path's bound ([`CALL_SCRATCH`])
            // across items (resetting after each item and trimming spikes above
            // `PAR_CALL_SCRATCH_KEEP`); use a temporary frame on re-entrant nested `call_scratch`
            // invocations. Refuse the solve before it publishes any results if allocation fails.
            let result = PAR_MAP_SCRATCH.with(|slot| -> Result<(), blaze_mem::MemError> {
                let Ok(mut guard) = slot.try_borrow_mut() else {
                    let frame = Frame::with_reserve(CALL_SCRATCH, Tag::Expand)?;
                    let erased = Erased::new(&frame);
                    work(erased.arena());
                    return Ok(());
                };
                let local = match *guard {
                    Some(ref mut frame) => frame,
                    None => guard.insert(Frame::with_reserve(CALL_SCRATCH, Tag::Expand)?),
                };
                {
                    let erased = Erased::new(&*local);
                    work(erased.arena());
                }
                local.reset();
                if local.committed() > PAR_CALL_SCRATCH_KEEP {
                    local.trim(PAR_CALL_SCRATCH_KEEP);
                }
                Ok(())
            });
            return match result {
                Ok(()) => blaze_scope::task::Scratch::Reset,
                Err(error) => {
                    self.failure.lock().get_or_insert_with(|| std::format!("parallel macro scratch ({CALL_SCRATCH} bytes): {error}"));
                    blaze_scope::task::Scratch::Kept
                }
            };
        }
        self.meter.call_scratch(work)
    }

    fn solve_scratch(&self, work: &mut dyn FnMut(blaze_own::Alloc<'_>)) -> blaze_scope::task::Scratch {
        self.meter.solve_scratch(work)
    }

    fn track_by_place(&self) -> bool {
        false
    }

    fn block_scopes(&self) -> blaze_scope::surface::BlockScopes {
        self.block_scopes
    }

    fn outline_files<'a>(
        &self,
        krate: &'a str,
        files: &[(&'a str, &'a str)],
        edition: blaze_surface::Edition,
        defaults: blaze_zir::Extensions,
        alloc: blaze_own::Alloc<'a>,
        out: &mut blaze_scope::GuardedVec<'a, blaze_zir::file_items::Outline<'a>>,
    ) -> Result<(), blaze_scope::resolve::NamesError<'a>> {
        let par_workers = usize::try_from(self.workers.get().min(self.cx.workers())).unwrap_or(1);
        if let Some(cache) = self.outlines {
            use crate::engine_names::engine_outlines::OutlineCacheKey;
            if let &[(path, text)] = files {
                let file_defaults = edition::default_extensions_for_path(path, defaults);
                let key = OutlineCacheKey::of(text, edition, file_defaults);
                if let Some(hit) = cache.get_key_into(&key, alloc) {
                    out.push(hit);
                    return Ok(());
                }
                let parsed = blaze_scope::resolve::SharedOutline::parse_with_defaults(text, edition, file_defaults, self.heap);
                out.push(parsed.copy_into(alloc));
                cache.insert_key(key, parsed);
                return Ok(());
            }
            let n = files.len();
            let mut cached_slots: blaze_own::Vec<Option<blaze_zir::file_items::Outline<'a>>, blaze_own::Alloc<'a>> =
                blaze_own::Vec::with_capacity_in(n, alloc);
            let mut misses: blaze_own::Vec<(usize, OutlineCacheKey), Global> = blaze_own::Vec::new_in(Global);
            for (idx, &(path, text)) in files.iter().enumerate() {
                let file_defaults = edition::default_extensions_for_path(path, defaults);
                let key = OutlineCacheKey::of(text, edition, file_defaults);
                if let Some(hit) = cache.get_key_into(&key, alloc) {
                    cached_slots.push(Some(hit));
                } else {
                    cached_slots.push(None);
                    misses.push((idx, key));
                }
            }
            if !misses.is_empty() {
                let heap = self.heap;
                if misses.len() < 2 || par_workers <= 1 {
                    for &(idx, key) in misses.iter() {
                        let Some(&(path, text)) = files.get(idx) else { continue };
                        let file_defaults = edition::default_extensions_for_path(path, defaults);
                        let parsed = blaze_scope::resolve::SharedOutline::parse_with_defaults(text, edition, file_defaults, heap);
                        if let Some(slot) = cached_slots.get_mut(idx) {
                            *slot = Some(parsed.copy_into(alloc));
                        }
                        cache.insert_key(key, parsed);
                    }
                } else {
                    let miss_count = misses.len();
                    let misses_slice = misses.as_slice();
                    let next = AtomicUsize::new(0);
                    let next_ref = &next;
                    let scope = self.cx.scope();
                    scope.narrow_workers(self.workers, bstd::task::Class::Foreground);
                    let helpers = par_workers.saturating_sub(1).min(miss_count.saturating_sub(1));
                    let mut jobs = blaze_own::Vec::with_capacity_in(helpers, alloc);
                    for _ in 0..helpers {
                        jobs.push(scope.may_overlap("names: outline module file", 64 << 10, move |_| {
                            let mut local: blaze_own::Vec<(usize, blaze_scope::resolve::SharedOutline<'static>), blaze_own::SharedAlloc<'static>> =
                                blaze_own::Vec::new_in(heap);
                            loop {
                                let m = next_ref.fetch_add(1, Ordering::Relaxed);
                                let Some(&(file_idx, _)) = misses_slice.get(m) else { break };
                                let Some(&(path, text)) = files.get(file_idx) else { break };
                                let file_defaults = edition::default_extensions_for_path(path, defaults);
                                let parsed = blaze_scope::resolve::SharedOutline::parse_with_defaults(text, edition, file_defaults, heap);
                                local.push((m, parsed));
                            }
                            Ok::<_, core::convert::Infallible>(local)
                        }));
                    }
                    let mut miss_slots: blaze_own::Vec<Option<blaze_scope::resolve::SharedOutline<'static>>, blaze_own::SharedAlloc<'static>> =
                        blaze_own::Vec::with_capacity_in(miss_count, heap);
                    miss_slots.resize_with(miss_count, || None);
                    loop {
                        let m = next_ref.fetch_add(1, Ordering::Relaxed);
                        let Some(&(file_idx, _)) = misses_slice.get(m) else { break };
                        let Some(&(path, text)) = files.get(file_idx) else { break };
                        let file_defaults = edition::default_extensions_for_path(path, defaults);
                        let parsed = blaze_scope::resolve::SharedOutline::parse_with_defaults(text, edition, file_defaults, heap);
                        if let Some(slot) = miss_slots.get_mut(m) {
                            *slot = Some(parsed);
                        }
                    }
                    let mut failed = None;
                    for job in jobs {
                        match job.join(self.cx) {
                            Ok(local) => {
                                for (m, parsed) in local {
                                    if let Some(slot) = miss_slots.get_mut(m) {
                                        *slot = Some(parsed);
                                    }
                                }
                            }
                            Err(why) => {
                                failed.get_or_insert((krate, why));
                            }
                        }
                    }
                    let joined = scope.join(self.cx);
                    if let Some((path, why)) = failed.or_else(|| joined.err().map(|why| (krate, why))) {
                        let words = blaze_own::format_in!(self.heap, "{why}");
                        return Err(blaze_scope::resolve::NamesError::OutlineWorker {
                            krate,
                            path,
                            why: blaze_own::Box::leak_static(words.into_boxed_str()),
                        });
                    }
                    for (m, slot) in miss_slots.into_iter().enumerate() {
                        let Some(&(file_idx, key)) = misses_slice.get(m) else { continue };
                        let parsed = match slot {
                            Some(file) => file,
                            None => {
                                let Some(&(path, text)) = files.get(file_idx) else { continue };
                                let file_defaults = edition::default_extensions_for_path(path, defaults);
                                blaze_scope::resolve::SharedOutline::parse_with_defaults(text, edition, file_defaults, heap)
                            }
                        };
                        if let Some(dst) = cached_slots.get_mut(file_idx) {
                            *dst = Some(parsed.copy_into(alloc));
                        }
                        cache.insert_key(key, parsed);
                    }
                }
            }
            out.reserve(n);
            for (idx, slot) in cached_slots.into_iter().enumerate() {
                match slot {
                    Some(outlined) => out.push(outlined),
                    None => {
                        let Some(&(path, text)) = files.get(idx) else { continue };
                        let file_defaults = edition::default_extensions_for_path(path, defaults);
                        let parsed = blaze_scope::resolve::SharedOutline::parse_with_defaults(text, edition, file_defaults, self.heap);
                        out.push(parsed.into_frame(alloc));
                    }
                }
            }
            return Ok(());
        }
        if files.len() < 2 || par_workers <= 1 {
            return self.meter.outline_files(krate, files, edition, defaults, alloc, out);
        }
        let n = files.len();
        let heap = self.heap;
        let next = AtomicUsize::new(0);
        let next_ref = &next;
        let scope = self.cx.scope();
        scope.narrow_workers(self.workers, bstd::task::Class::Foreground);
        let helpers = par_workers.saturating_sub(1).min(n.saturating_sub(1));
        let mut jobs = blaze_own::Vec::with_capacity_in(helpers, alloc);
        for _ in 0..helpers {
            jobs.push(scope.may_overlap("names: outline module file", 64 << 10, move |_| {
                let mut local: blaze_own::Vec<(usize, blaze_scope::resolve::SharedOutline<'static>), blaze_own::SharedAlloc<'static>> =
                    blaze_own::Vec::new_in(heap);
                loop {
                    let idx = next_ref.fetch_add(1, Ordering::Relaxed);
                    let Some(&(path, text)) = files.get(idx) else {
                        break;
                    };
                    let file_defaults = edition::default_extensions_for_path(path, defaults);
                    let parsed = blaze_scope::resolve::SharedOutline::parse_with_defaults(text, edition, file_defaults, heap);
                    local.push((idx, parsed));
                }
                Ok::<_, core::convert::Infallible>(local)
            }));
        }
        // Caller participates immediately via atomic index stealing (zero per-file spawn wait).
        let mut slots: blaze_own::Vec<Option<blaze_scope::resolve::SharedOutline<'static>>, blaze_own::SharedAlloc<'static>> =
            blaze_own::Vec::with_capacity_in(n, heap);
        slots.resize_with(n, || None);
        loop {
            let idx = next_ref.fetch_add(1, Ordering::Relaxed);
            let Some(&(path, text)) = files.get(idx) else {
                break;
            };
            let file_defaults = edition::default_extensions_for_path(path, defaults);
            let parsed = blaze_scope::resolve::SharedOutline::parse_with_defaults(text, edition, file_defaults, heap);
            if let Some(slot) = slots.get_mut(idx) {
                *slot = Some(parsed);
            }
        }
        let mut failed = None;
        for job in jobs {
            match job.join(self.cx) {
                Ok(local) => {
                    for (idx, parsed) in local {
                        if let Some(slot) = slots.get_mut(idx) {
                            *slot = Some(parsed);
                        }
                    }
                }
                Err(why) => {
                    failed.get_or_insert((krate, why));
                }
            }
        }
        let joined = scope.join(self.cx);
        if let Some((path, why)) = failed.or_else(|| joined.err().map(|why| (krate, why))) {
            let words = blaze_own::format_in!(self.heap, "{why}");
            return Err(blaze_scope::resolve::NamesError::OutlineWorker { krate, path, why: blaze_own::Box::leak_static(words.into_boxed_str()) });
        }
        out.reserve(n);
        for (idx, slot) in slots.into_iter().enumerate() {
            let parsed = match slot {
                Some(file) => file,
                None => {
                    let Some(&(path, text)) = files.get(idx) else { continue };
                    let file_defaults = edition::default_extensions_for_path(path, defaults);
                    blaze_scope::resolve::SharedOutline::parse_with_defaults(text, edition, file_defaults, heap)
                }
            };
            out.push(parsed.into_frame(alloc));
        }
        Ok(())
    }
}

/// The most one macro call's working memory holds on a parallel worker
/// ([`FilePar::call_scratch`], and names.rs's wave scratch): derived from the serial call
/// scratch's share ([`CALL_SHARE`] of [`SCOPE_FRAME`], 4 GiB), so a call has the same room on
/// either path. Still a root of its own: a worker cannot take a share of the task's frame,
/// which is not `Sync` (bounds-have-parents.md, "Not built"). Committed as used; past it the
/// call's allocation fails as a crate frame's does.
pub(crate) const CALL_SCRATCH: usize = SCOPE_FRAME / 4;

/// A crate whose resolution failed before or around its solve, `words` saying why.
fn failed_scope(words: String, kept: blaze_own::SharedAlloc<'static>) -> Resolution {
    Resolution::Made {
        resolved: Resolved {
            out: crate::work::failed_out(),
            payload: sections::write(0, [&[][..]; sections::SECTIONS]),
            files: std::vec::Vec::new(),
            absent: std::vec::Vec::new(),
            data: std::vec::Vec::new(),
            findings: blaze_own::Vec::new_in(kept),
            left_package: blaze_own::Vec::new_in(Global),
            failed: Some(words),
            failed_calls: blaze_own::Vec::new_in(Global),
            module_missing: blaze_own::Vec::new_in(kept),
            test_marks: blaze_own::Vec::new_in(Global),
            expansions: crate::work::Extras::none(),
            used_dep_prefixes: None,
        },
        ok: false,
        unresolved: 0,
        oracle: None,
        d189: None,
    }
}

/// The frame the differential's `Modules` side is kept in between its two solves
/// (blaze-scope `ModulesSide`: each impl's row and header, the chains of the modules impls are
/// written in). Its size is the crate's impl count, never a solve's; outgrowing it is the
/// crate's verdict line (rule 18), never raised to fit.
const SIDE_FRAME: usize = 256 << 20;

/// Each of the differential's two whole solves' own frame ([`blocks_differential`]): derived
/// from the crate task frame's own part (its [`SCOPE_FRAME`] less its three quarter-shares), the
/// room one crate's solve had before. Still roots: the differential runs after the crate's job,
/// and a share of the crate's frame is the next port (bounds-have-parents.md).
const SOLVE_FRAME: usize = SCOPE_FRAME / 4;

/// D189 step 4's `--block-scopes=bodies` differential of one crate (blaze-scope crate_scope.rs
/// `block_scopes_modules_side` then `block_scopes_bodies_side`): its verdict line when it
/// differs or did not run, `None` when it agrees. Never in the crate's frame, and its two whole
/// solves never in one frame: the `Modules` solve runs in a frame of its own, what the
/// comparison reads of it is copied into [`SIDE_FRAME`], its frame is dropped, and only then
/// does the `Bodies` solve (with every held body's) run in a frame of its own. With both in one
/// 4 GiB frame, tempo's `core` panicked at 4,411,162,624 bytes committed of 4,294,967,296;
/// the peak is now the larger of the two solves. Each half under its own `unwinding`, so a
/// panic or a frame it outgrows is this crate's verdict line, never the crate's job (rule 20).
/// The span is the proof it ran (rule 61).
fn blocks_differential(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    job: &ScopeJob<'_>,
    env: Option<&blaze_scope::crate_env::CrateEnv<'_>>,
    callers: &[(usize, usize, blaze_expand::Edition)],
    metered: &super::metered::Metered<'_>,
    now: &dyn Fn() -> u64,
) -> (BlocksTally, Option<blaze_own::String<blaze_own::SharedAlloc<'static>>>) {
    let crate_name = job.input.name;
    let span = cx.span("crate scope: block scopes differential");
    let side_frame = match Frame::with_reserve(SIDE_FRAME, Tag::Nameres) {
        Ok(f) => f,
        Err(error) => return (BlocksTally::failed(), Some(blaze_own::format_in!(job.kept, "block scopes differential: crate `{crate_name}`: DID NOT RUN: the `Modules` side's frame ({SIDE_FRAME} bytes) could not be reserved: {error:?}"))),
    };
    let side_erased = Erased::new(&side_frame);
    let out = side_erased.bump();

    // The `Modules` solve, in its own frame, dropped at the end of this block.
    let modules = {
        let span = span.span("block scopes differential: the `Modules` solve");
        let own = match Frame::with_reserve(SOLVE_FRAME, Tag::Nameres) {
            Ok(own) => own,
            Err(error) => return (BlocksTally::failed(), Some(blaze_own::format_in!(job.kept, "block scopes differential: crate `{crate_name}`: DID NOT RUN: the `Modules` solve's frame ({SOLVE_FRAME} bytes) could not be reserved: {error:?}"))),
        };
        let ran = crate::work::unwinding(|| {
            let erased = Erased::new(&own);
            let bump = erased.bump();
            let alloc = bump.alloc();
            let texts = JobTexts {
                cx: &span,
                root,
                frame: &own,
                packs: job.packs,
                outlined: job.outlined,
                corrected: job.corrected,
                env: env.map(|env| (job.at, env)),
                envs: None,
                read: RefCell::new(std::vec::Vec::new()),
                unread: RefCell::new(blaze_own::Vec::new_in(&own)),
                data: RefCell::new(std::vec::Vec::new()),
                left: RefCell::new(std::vec::Vec::new()),
                procs: crate::job_texts::Procs::of(job.procs),
                own: Some(job.at),
                callers,
                by_need: None,
                run_stopped: core::cell::Cell::new(None),
                proc_exports_cache: core::cell::OnceCell::new(),
                activity: job.board.map(|board| (board, job.clock)),
            };
            let par = FilePar { cx: &span, meter: metered, heap: job.kept, workers: job.workers, oracle: NamesOracle::Off, now, seen: RefCell::new(None), in_par_map: AtomicUsize::new(0), failure: blaze_core::lock::Lock::new("names.parallel_failure", None), block_scopes: blaze_scope::surface::BlockScopes::Modules, outlines: None };
            // The differential's two solves take bytes and check them again: an oracle's path,
            // off the command's (`--block-scopes=bodies` only).
            let deps = with alloc = alloc {
                let mut deps = crate::guarded::Scratch::with_capacity(job.deps.len());
                deps.extend_from_iter(job.deps.iter().map(|proof| proof.bytes()));
                deps
            };
            let solved = blaze_scope::crate_scope::block_scopes_modules_side(&job.input, &deps, job.sysroot, &texts, job.at, &par, Prepares::new_in(bump), bump, out);
            if let Some(why) = par.failure.lock().take() {
                return Err(blaze_own::format_in!(job.kept, "block scopes differential: {crate_name}: DID NOT RUN: {why}"));
            }
            solved
                .map_err(|error| blaze_own::format_in!(job.kept, "block scopes differential: crate `{crate_name}`: DID NOT RUN: {error}"))
        });
        match ran {
            Ok(Ok(side)) => side,
            Ok(Err(words)) => return (BlocksTally::failed(), Some(words)),
            Err(crate::work::Panicked) => {
                return (
                    BlocksTally::failed(),
                    Some(blaze_own::format_in!(job.kept, "block scopes differential: crate `{crate_name}`: DID NOT RUN: the `Modules` solve panicked in its own frame ({} bytes committed of {SOLVE_FRAME}; the side's frame {} of {SIDE_FRAME})", own.committed(), side_frame.committed())),
                );
            }
        }
    };

    // The `Bodies` solve and every held body's, in a frame of their own.
    let span = span.span("block scopes differential: the `Bodies` solve");
    let own = match Frame::with_reserve(SOLVE_FRAME, Tag::Nameres) {
        Ok(own) => own,
        Err(error) => return (BlocksTally::failed(), Some(blaze_own::format_in!(job.kept, "block scopes differential: crate `{crate_name}`: DID NOT RUN: the `Bodies` solve's frame ({SOLVE_FRAME} bytes) could not be reserved: {error:?}"))),
    };
    let ran = crate::work::unwinding(|| {
        let erased = Erased::new(&own);
        let bump = erased.bump();
        let alloc = bump.alloc();
        let texts = JobTexts {
            cx: &span,
            root,
            frame: &own,
            packs: job.packs,
            outlined: job.outlined,
            corrected: job.corrected,
            env: env.map(|env| (job.at, env)),
            envs: None,
            read: RefCell::new(std::vec::Vec::new()),
            unread: RefCell::new(blaze_own::Vec::new_in(&own)),
            data: RefCell::new(std::vec::Vec::new()),
            left: RefCell::new(std::vec::Vec::new()),
            procs: crate::job_texts::Procs::of(job.procs),
            own: Some(job.at),
            callers,
            by_need: None,
            run_stopped: core::cell::Cell::new(None),
            proc_exports_cache: core::cell::OnceCell::new(),
            activity: job.board.map(|board| (board, job.clock)),
        };
        let par = FilePar { cx: &span, meter: metered, heap: job.kept, workers: job.workers, oracle: NamesOracle::Off, now, seen: RefCell::new(None), in_par_map: AtomicUsize::new(0), failure: blaze_core::lock::Lock::new("names.parallel_failure", None), block_scopes: blaze_scope::surface::BlockScopes::Modules, outlines: None };
        let deps = with alloc = alloc {
            let mut deps = crate::guarded::Scratch::with_capacity(job.deps.len());
            deps.extend_from_iter(job.deps.iter().map(|proof| proof.bytes()));
            deps
        };
        let solved = blaze_scope::crate_scope::block_scopes_bodies_side(&modules, &job.input, &deps, job.sysroot, &texts, job.at, &par, Prepares::new_in(bump), bump);
        if let Some(why) = par.failure.lock().take() {
            return (BlocksTally::failed(), Some(blaze_own::format_in!(job.kept, "block scopes differential: {crate_name}: DID NOT RUN: {why}")));
        }
        match solved {
            Ok(verdict) if verdict.agrees() => (BlocksTally::of(&verdict), None),
            Ok(verdict) => (BlocksTally::of(&verdict), Some(blaze_own::format_in!(job.kept, "{verdict}"))),
            Err(error) => (BlocksTally::failed(), Some(blaze_own::format_in!(job.kept, "block scopes differential: crate `{crate_name}`: DID NOT RUN: {error}"))),
        }
    });
    match ran {
        Ok(out) => out,
        Err(crate::work::Panicked) => (
            BlocksTally::failed(),
            Some(blaze_own::format_in!(job.kept, "block scopes differential: crate `{crate_name}`: DID NOT RUN: the `Bodies` solve panicked in its own frame ({} bytes committed of {SOLVE_FRAME})", own.committed())),
        ),
    }
}

fn resolve_metered(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    job: &ScopeJob<'_>,
    shared_prepares: Option<&SharedPrepares>,
    frame: &Frame,
    metered: &super::metered::Metered<'_>,
) -> Resolution {
    match resolve_single_pass(cx, root, job, job.block_scopes, shared_prepares, frame, metered) {
        SinglePass::Done(resolution) => resolution,
        SinglePass::NeedModulesSections { d189 } => {
            debug_assert!(job.block_scopes == blaze_scope::surface::BlockScopes::Bodies);
            // blaze_scope::resolve::blocks_of either holds a body (D189) or enters its items
            // into the crate's scopes (Sections 2/3). BodyFrame can read the held scopes, but
            // omitting those items from the primary records would change their bytes and cells.
            let mod_frame = match Frame::with_reserve(SCOPE_FRAME, Tag::Nameres) {
                Ok(f) => f,
                Err(error) => {
                    return failed_scope(
                        std::format!(
                            "crate `{}`: its module-scope compatibility frame ({SCOPE_FRAME} bytes) could not be reserved: {error:?}",
                            job.input.name
                        ),
                        job.kept,
                    );
                }
            };
            match resolve_single_pass(cx, root, job, blaze_scope::surface::BlockScopes::Modules, shared_prepares, &mod_frame, metered) {
                SinglePass::Done(mut resolution) => {
                    if let Resolution::Made { d189: slot, .. } = &mut resolution {
                        *slot = d189;
                    }
                    resolution
                }
                SinglePass::NeedModulesSections { .. } => {
                    failed_scope(
                        std::format!("crate `{}`: `BlockScopes::Modules` pass unexpectedly requested module sections", job.input.name),
                        job.kept,
                    )
                }
            }
        }
    }
}

enum SinglePass {
    Done(Resolution),
    NeedModulesSections { d189: Option<crate::engine_names::D189Sidecar> },
}

fn resolve_single_pass(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    job: &ScopeJob<'_>,
    block_scopes: blaze_scope::surface::BlockScopes,
    shared_prepares: Option<&SharedPrepares>,
    frame: &Frame,
    metered: &super::metered::Metered<'_>,
) -> SinglePass {
    let failed_with = |words| SinglePass::Done(failed_scope(words, job.kept));
    let cx = cx.span("crate scope: resolve one crate's names");
    let par_workers = usize::try_from(job.workers.get().min(cx.workers())).unwrap_or(1);
    // Declared BEFORE `erased` and `texts` so its backing `Root` outlives `'a` (every
    // `CrateNames<'a>` / `DeclsBuilder<'a>` / `ExpansionText<'a>` allocated in it).
    // An arena that cannot be reserved fails the crate, naming it (rules 3, 19), never a quiet
    // serial solve in its place.
    // A child of the crate's frame: its reservation a share of the frame's bound, taken here on
    // the frame's thread, the workers then bumping in it lock-free (blaze-mem bound.rs).
    let par_arena: Option<blaze_mem::SharedChild<'_, 'static>> = if par_workers > 1 {
        match frame.shared_child(blaze_mem::ChildOpts { name: PAR_ARENA_NAME, share: PAR_SHARE }, Tag::Nameres, job.kept) {
            Ok(child) => Some(child),
            Err(error) => return failed_with(std::format!("crate `{}`: its parallel arena, a quarter of its task frame's {} bytes, could not be had: {error}", job.input.name, frame.reserved())),
        }
    } else {
        None
    };
    let parallel_bump = par_arena.as_ref().map(|child| Bump::of(child.bump()));
    let effective_workers = if parallel_bump.is_some() { par_workers } else { 1 };
    let resolve_opts = ResolveOpts { write_inner: false, parallel_bump, par_workers: effective_workers };
    let erased = Erased::new(frame);
    let bump = erased.bump();
    let alloc = bump.alloc();
    let crate_name = job.input.name;
    let env = match job.env {
        None => None,
        Some(lent) => match lent.copy_in(bump) {
            Ok(env) => Some(&*blaze_own::Box::into_bump_ref(blaze_own::Box::new_in(env, frame))),
            Err(error) => return failed_with(std::format!("crate `{crate_name}`: its environment's build-script record did not open again: {error:?}")),
        },
    };
    let callers: &[(usize, usize, blaze_expand::Edition)] = blaze_own::Box::into_bump_ref(blaze_own::Box::new_in([(job.at, job.at, job.input.edition)], frame));
    let texts = JobTexts {
        cx: &cx,
        root,
        frame,
        packs: job.packs,
        outlined: job.outlined,
        corrected: job.corrected,
        env: env.map(|env| (job.at, env)),
        envs: None,
        read: RefCell::new(std::vec::Vec::new()),
        unread: RefCell::new(blaze_own::Vec::new_in(frame)),
        data: RefCell::new(std::vec::Vec::new()),
        left: RefCell::new(std::vec::Vec::new()),
        procs: crate::job_texts::Procs::of(job.procs),
        own: Some(job.at),
        callers,
        by_need: None,
        run_stopped: core::cell::Cell::new(None),
        proc_exports_cache: core::cell::OnceCell::new(),
        activity: job.board.map(|board| (board, job.clock)),
    };
    let now = || crate::engine_times::ns(job.clock.now().since_start());
    let (done, seen) = {
        let par_texts = ParTexts::new(&texts);
        let solve = cx.span("crate scope: resolve_crate");
        let par = FilePar {
            cx: &solve,
            meter: metered,
            heap: job.kept,
            workers: job.workers,
            oracle: job.oracle,
            now: &now,
            seen: RefCell::new(None),
            in_par_map: AtomicUsize::new(0),
            failure: blaze_core::lock::Lock::new("names.parallel_failure", None),
            block_scopes,
            outlines: shared_prepares.and_then(SharedPrepares::outlines),
        };
        #[cfg(test)]
        tests::SOLVES.with(|count| count.set(count.get() + 1));
        let solved = crate::work::unwinding(|| match shared_prepares {
            Some(shared) => resolve_crate_verified_with(&job.input, job.deps, job.sysroot, &par_texts, job.at, &par, shared.prepares(), resolve_opts, bump),
            None => {
                // When parallel workers are active without a stage-wide `SharedPrepares`, back
                // the crate's `Prepares` with the thread-safe `parallel_bump` (`Root`) so worker
                // threads never allocate into the single-threaded `frame`.
                let local_prepares = Prepares::new_in(parallel_bump.unwrap_or(bump));
                resolve_crate_verified_with(&job.input, job.deps, job.sysroot, &par_texts, job.at, &par, local_prepares, resolve_opts, bump)
            }
        });
        if let Some(why) = par.failure.lock().take() {
            return failed_with(std::format!("crate {crate_name}: {why}"));
        }
        let done = match solved {
            Ok(done) => done,
            // The solve panicked (its message is above; a parallel helper's failure reaches
            // here through `FilePar::map`). The crate fails alone (rule 20), saying which of its
            // allocators refused, read at the source as engine_bodies.rs `frame_limit` does:
            // the bstd panic names only the type and size it wanted.
            Err(crate::work::Panicked) => {
                let crate_name = job.input.name;
                let used = frame.committed();
                // Each allocator's own account (blaze-own `Describe`): the arena's, then the
                // frame's. A full call or solver scratch (held by `metered`) is named in the
                // panic's own message above (blaze-own `fail_in`).
                let arena = par_arena.as_ref().and_then(|child| blaze_own::alloc_ref::Describe::refusal(child.bump()));
                let words = match (arena, frame.take_refusal()) {
                    (Some(full), _) => ArenaFull { crate_name, full }.words(),
                    (None, Some(full)) => std::format!("crate `{crate_name}`: resolving its names, its task frame is full (names/scope.rs `SCOPE_FRAME`): {full}"),
                    (None, None) => std::format!("crate `{crate_name}`: resolving its names panicked (its message is above) with {used} of its frame's {} bytes committed", frame.reserved()),
                };
                return SinglePass::Done(Resolution::Panicked { used: used as u64, words });
            }
        };
        (done, par.seen.into_inner())
    };
    // Return every committed page of `CALL_SCRATCH` back to the OS immediately after solving
    // finishes (while `solve_scratch` already trimmed to 0 inside `Par::solve_scratch`), so
    // macro-expansion scratch frames do not sit dirty alongside `SCOPE_FRAME` and `scope_record`.
    metered.trim_scratch();
    if let Some(path) = texts.stale_checkout() {
        return SinglePass::Done(Resolution::Stale(String::from(path)));
    }
    if let crate::job_texts::Packs::SyncLazy(lazy, _) = job.packs {
        if let Some(why) = lazy.refused() {
            let words = bstd::mem::format_in!(frame, "crate `{crate_name}`: {why}");
            return failed_with(String::from(words.as_str()));
        }
    }
    // Single-pass D189 sidecar encoding (`BZHB` v2, `BZMT` v5, and `ItemsRecord` v21 with
    // `MacroEffect`s) directly from this `BlockScopes::Bodies` solve.
    let d189 = if let (blaze_scope::surface::BlockScopes::Bodies, Ok(done_ok)) = (block_scopes, done.as_ref()) {
        let sidecar = crate::engine_names::encode_d189_sidecar(done_ok.names, alloc);
        if !done_ok.names.bodies.is_empty() {
            return SinglePass::NeedModulesSections { d189: sidecar };
        }
        sidecar
    } else {
        None
    };
    // The crate's comparison, its items named by path while its names are at hand.
    let oracle = match (job.oracle.on(), seen) {
        (true, Some(seen)) => Some(oracle_crate(crate_name, seen, done.as_ref().ok().map(|done| done.names), job.kept)),
        (false, _) | (true, None) => None,
    };
    // `--block-scopes=bodies` (D189 step 4, proof 3): the crate solved again under each
    // block-scope strategy, its own texts read afresh (the crate's read list above is not
    // touched), and its impl tables compared. Every crate adds its tally to the oracle's
    // block-scopes count line (`o.blocks`); one that differs or did not run also gives its
    // verdict line (`o.blocks_line`), listed under its own cap (engine_check.rs). The span is the
    // proof it ran (rule 61).
    let oracle = match (job.oracle.blocks(), oracle) {
        (true, Some(mut o)) => {
            let (tally, line) = blocks_differential(&cx, root, job, env, callers, metered, &now);
            metered.trim_scratch();
            o.blocks = Some(tally);
            o.blocks_line = line;
            Some(o)
        }
        (_, o) => o,
    };
    metered.outside(super::metered::Outside::Record);
    // Each include that left its package inside the workspace (D111): a warning finding at
    // its call, placed in the crate's own files (none when the crate failed or is external).
    let left_package = match (job.member, &done) {
        (true, Ok(done)) => crate::names::include_outside::findings(done.names, &texts.left.borrow(), job.input.shown_from),
        (false, _) | (true, Err(_)) => blaze_own::Vec::new_in(Global),
    };
    // The out of a resolved crate: its names record here, its files below ([`OUT_DOMAIN`]);
    // `None`: failed ([`crate::work::failed_out`]).
    // Each failed or refused macro call of the crate's own code (a `main` the implicit
    // `::std::main` did not write among them): an error finding at the call with its reason.
    let failed_calls = match (job.member, &done) {
        (true, Ok(done)) => crate::names::failed_call::findings(done.names, bump),
        (false, _) | (true, Err(_)) => blaze_own::Vec::new_in(Global),
    };
    // Each `mod` of the crate's own code whose file is at neither place (or whose `#[path]`
    // names none): an error finding at the `mod` item (E0583; cfg decided by the walk). The
    // module is empty for the rest of the crate, which is still solved.
    let module_missing = match (job.member, &done) {
        (true, Ok(done)) => crate::names::module_missing::findings(done.names, job.kept),
        (false, _) | (true, Err(_)) => blaze_own::Vec::new_in(job.kept),
    };
    // The crate's failed dependencies (each handed as an error record, engine_names.rs): a path
    // that fails behind one (written into it, or through a glob or import that failed into it)
    // waits on it, counted, never a finding (plan row A8, rule 19; blaze-scope waits_on.rs).
    let failed_deps = with alloc = alloc {
        let mut failed_deps = crate::guarded::Scratch::new();
        failed_deps.extend_from_iter(job.input.deps.iter().filter_map(|(called, at)| {
            let (key, name) = blaze_scope::crate_scope::error_record_crate(job.deps.get(*at)?.bytes())?;
            Some(blaze_scope::waits_on::FailedDep { called: Some(*called), name, key })
        }));
        failed_deps
    };
    let has_surface = !texts.read.borrow().is_empty() || !texts.unread.borrow().is_empty();
    let used_dep_prefixes = match (job.member, &done) {
        (true, Ok(done)) => {
            let prefixes = done.used_dep_prefixes(alloc);
            let mut owned = blaze_own::Vec::with_capacity_in(prefixes.len(), Global);
            owned.extend_from_slice(&prefixes);
            Some(owned)
        }
        (false, _) | (true, Err(_)) => None,
    };
    let (out, payload, findings, failed, ok, unresolved, test_marks, expansions) = match done {
        Ok(done) => match scope_record(&cx, job.workers, &done, crate_name, job.member, has_surface, &blaze_scope::waits_on::WaitsOn::of(done.names, &failed_deps, alloc), metered, job.kept) {
            Ok(record) => {
                // Exports + Section 2 (`names_record`) + Section 3 (`items_record`) + expansion
                // directory digest (rule 21): replaces the dead `done.inner` serialization while
                // covering every public and private name, item, and expansion of the crate.
                let mut out = blaze_ids::Hasher::new(OUT_DOMAIN);
                out.update(&u64::try_from(done.record.len()).unwrap_or(u64::MAX).to_le_bytes()).update(&done.record);
                out.id(&record.names_out);
                out.id(&record.items_out);
                out.id(&record.expansions_out);
                (Some(out), record.payload, record.findings, record.tests_refused, true, record.unresolved, record.test_marks, record.expansions)
            }
            Err(unwritten) => (
                None,
                sections::write(0, [&[][..]; sections::SECTIONS]),
                blaze_own::Vec::new_in(job.kept),
                Some(std::format!("{unwritten}")),
                true,
                0,
                blaze_own::Vec::new_in(Global),
                crate::work::Extras::none(),
            ),
        },
        Err(CrateScopeError::Need(keys)) => return SinglePass::Done(Resolution::Need(keys.iter().copied().collect())),
        // The crate's typed failure is its answer: a record whose out
        // says failed, with the files it read so far as its read list, so it stands until
        // one of them moves and a reader of it fails `Waited` on it.
        Err(error) => (
            None,
            sections::write(0, [&[][..]; sections::SECTIONS]),
            blaze_own::Vec::new_in(job.kept),
            Some(std::format!("crate `{crate_name}`: its names could not be resolved: {error:?}")),
            false,
            0,
            blaze_own::Vec::new_in(Global),
            crate::work::Extras::none(),
        ),
    };
    // The drive names a module file by its slot (`x.rs` for `x/mod.rs` too, sweep.rs): a
    // read of either place is a read of the slot's `Surface`.
    let (mut read, mut lacked): (std::vec::Vec<String, Global>, std::vec::Vec<String, Global>) = (std::vec::Vec::new(), std::vec::Vec::new());
    for (path, text) in texts.read.into_inner() {
        match text {
            Some(_) => read.push(String::from(path)),
            None => lacked.push(String::from(path)),
        }
    }
    // A file read `Unknown` (there, not module text: job_texts.rs `unread`) is a read of the
    // file as any other, so the answer (this job's failure) is asked again when it moves.
    for (path, _) in texts.unread.into_inner().iter() {
        read.push(String::from(*path));
    }
    read.sort_unstable();
    lacked.sort_unstable();
    let (mut files, mut absent) = (read.clone(), lacked.clone());
    let looked = |slot: &str| [&read, &lacked].iter().any(|list| list.binary_search_by(|path| path.as_str().cmp(slot)).is_ok());
    for path in files.iter_mut().chain(absent.iter_mut()) {
        *path = slot_of(core::mem::take(path), looked);
    }
    files.sort_unstable();
    files.dedup();
    absent.sort_unstable();
    absent.dedup();
    absent.retain(|path| files.binary_search(path).is_err());
    // Each file read as data, with the slot of the file whose call read it: that file's
    // outline lists it as a data part, so it is the home its want names.
    let mut data: std::vec::Vec<(String, String), Global> =
        texts.data.into_inner().into_iter().map(|(path, from, _)| (String::from(path), slot_of(String::from(from), looked))).collect();
    data.sort_unstable();
    data.dedup();
    // The checkout files the crate holds, each at its own place (`x/mod.rs`, not its slot:
    // a body's file is matched by its path), sorted: what a body's check reads of the
    // items record to find its owner.
    let out = match out {
        Some(mut hasher) => {
            hasher.update(&(read.len() as u64).to_le_bytes());
            for path in read.iter() {
                hasher.update(&(path.len() as u64).to_le_bytes()).update(path.as_bytes());
            }
            hasher.finish()
        }
        None => crate::work::failed_out(),
    };
    SinglePass::Done(Resolution::Made {
        resolved: Resolved { out, payload, files, absent, data, findings, left_package, failed, failed_calls, module_missing, test_marks, expansions, used_dep_prefixes: if ok { used_dep_prefixes } else { None } },
        ok,
        unresolved,
        oracle,
        d189: if ok { d189 } else { None },
    })
}

/// The crate's comparison, owned on `kept`: its counts, and a line for each disagreement its
/// check kept naming the crate, the module by path, the namespace, the name and both answers,
/// each found item by its path where `names` declares it (else its key).
fn oracle_crate(krate: &str, seen: Seen, names: Option<&blaze_scope::resolve::CrateNames<'_>>, kept: blaze_own::SharedAlloc<'static>) -> OracleCrate {
    let mut lines = blaze_own::Vec::with_capacity_in(seen.examples.len() + 1, kept);
    for d in seen.examples.iter() {
        let module = Module { key: d.module, names };
        let whole = Answer { value: Some(d.whole), names };
        let decided = Answer { value: d.decided, names };
        lines.push(blaze_own::format_in!(kept, "crate `{krate}` module {module} {} `{}` ({:?}): whole solve {whole}, on demand {decided}", d.ns.name(), d.name, d.layer));
    }
    let links = match seen.links {
        SeenLinks::NotRun => OracleLinks::NotRun,
        SeenLinks::Agreed { modules, names, capped } => OracleLinks::Agreed { modules, names, capped },
        SeenLinks::Differ(words) => {
            lines.push(blaze_own::format_in!(kept, "crate `{krate}` names records: {words}"));
            OracleLinks::Differ
        }
    };
    let modules = names.map_or(0, |names| (names.tree.modules.len() + names.made.len()) as u64);
    OracleCrate { krate: blaze_own::String::from_str_in(krate, kept), cells: seen.cells, differences: seen.differences, waits: seen.waits, hops: seen.hops, modules, links, lines, blocks: None, blocks_line: None }
}

/// A module, printed by its path (`krate::a::b`) where the crate's names hold it, else its key.
struct Module<'n, 'a> {
    key: blaze_id::ItemKey,
    names: Option<&'n blaze_scope::resolve::CrateNames<'a>>,
}

impl core::fmt::Display for Module<'_, '_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self.names.and_then(|names| names.path_of(self.key)) {
            Some(path) => write!(f, "`{path}`"),
            None => write!(f, "{:x}", self.key),
        }
    }
}

/// A decided cell's value, a found item by its path.
struct Answer<'n, 'a> {
    value: Option<blaze_scope::CellValue>,
    names: Option<&'n blaze_scope::resolve::CrateNames<'a>>,
}

impl core::fmt::Display for Answer<'_, '_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        use blaze_scope::CellValue;
        let item = |f: &mut core::fmt::Formatter<'_>, def: blaze_surface::Def| -> core::fmt::Result {
            match self.names.and_then(|names| item_path(names, def)) {
                Some((path, "")) => write!(f, "`{path}` ({:?})", def.kind),
                Some((module, name)) => write!(f, "`{module}::{name}` ({:?})", def.kind),
                None => write!(f, "{:?} {:x}", def.kind, def.key),
            }
        };
        match self.value {
            None => write!(f, "undecided"),
            Some(CellValue::NotFound) => write!(f, "not found"),
            Some(CellValue::Outside) => write!(f, "outside (an import stage 1 does not follow)"),
            Some(CellValue::Found(def, vis)) => {
                item(f, def)?;
                write!(f, " {vis:?}")
            }
            Some(CellValue::Ambiguous(def, vis)) => {
                write!(f, "ambiguous, the first ")?;
                item(f, def)?;
                write!(f, " {vis:?}")
            }
        }
    }
}

/// Where `def` is declared among the crate's modules and calls: its module's path and its name
/// (a module: its own path and no name); an item a macro call wrote, by the call's module.
fn item_path<'n, 'a: 'n>(names: &'n blaze_scope::resolve::CrateNames<'a>, def: blaze_surface::Def) -> Option<(&'n str, &'n str)> {
    if def.kind == blaze_surface::DefKind::Module {
        return Some((names.path_of(def.key)?, ""));
    }
    let declares = |decls: &blaze_surface::DeclsBuilder<&'a str>| -> Option<&'a str> {
        decls.items.iter().find(|item| item.def.key == def.key).map(|item| item.name)
            .or_else(|| decls.macro_rules.iter().find(|m| m.def == def.key).map(|m| m.name))
    };
    for (module, (_, decls)) in names.decls.iter() {
        if let Some(name) = declares(decls.as_ref()) {
            return Some((names.path_of(*module)?, name));
        }
    }
    for (module, made) in names.made.iter() {
        if let Some(name) = declares(made.decls.as_ref()) {
            return Some((names.path_of(*module)?, name));
        }
    }
    for (call, expansion) in names.expansions.iter() {
        if let Some(name) = expansion.decls().and_then(declares) {
            return Some((names.path_of(call_module(names, *call)?)?, name));
        }
    }
    None
}

/// The module whose text, or whose call's expansion, holds macro call `call` (expansions
/// nest at most [`blaze_scope::MAX_EXPANSIONS`] deep: the walk is bounded by it, rule 18).
fn call_module<'a>(names: &blaze_scope::resolve::CrateNames<'a>, mut call: blaze_id::ItemKey) -> Option<blaze_id::ItemKey> {
    let holds = |decls: &blaze_surface::DeclsBuilder<&'a str>, call: blaze_id::ItemKey| decls.calls.iter().any(|c| c.call == call);
    for _ in 0..blaze_scope::MAX_EXPANSIONS {
        if let Some((module, _)) = names.decls.iter().find(|(_, (_, decls))| holds(decls.as_ref(), call)) {
            return Some(*module);
        }
        if let Some((module, _)) = names.made.iter().find(|(_, made)| holds(made.decls.as_ref(), call)) {
            return Some(*module);
        }
        call = *names.expansions.iter().find(|(_, expansion)| expansion.decls().map_or(false, |d| holds(d, call)))?.0;
    }
    None
}

pub(crate) struct FindingText(pub(crate) &'static str);

impl Resolved {
    /// File the resolver's ordered diagnostics in either check driver's record.
    pub(crate) fn file_findings<A: core::alloc::Allocator + Copy>(&self, made: &mut crate::work::Record<A>) -> Result<(), FindingText> {
        let mut finding = |rule, at, bytes: &[u8], what| -> Result<(), FindingText> {
            let words = core::str::from_utf8(bytes).map_err(|_| FindingText(what))?;
            made.find(rule, at, &[words]);
            Ok(())
        };
        for (rule, f) in &self.findings {
            finding(*rule, f.at, &f.message, "a path's segment is not UTF-8")?;
        }
        for f in &self.failed_calls {
            finding(super::failed_call::FAILED_CALL, f.at, &f.message, "a failed call's words are not UTF-8")?;
        }
        for f in self.module_missing.iter() {
            finding(f.rule, f.at, &f.message, "a module file's path is not UTF-8")?;
        }
        for (rule, f) in &self.test_marks {
            finding(*rule, f.at, &f.message, "a test finding's words are not UTF-8")?;
        }
        if let Some(words) = &self.failed {
            finding(crate::work::TASK_FAILED, (0, 0), words.as_bytes(), "a crate's failure is not UTF-8")?;
        }
        for f in &self.left_package {
            finding(super::include_outside::INCLUDE_OUTSIDE_PACKAGE, f.at, &f.message, "an included file's path is not UTF-8")?;
        }
        Ok(())
    }
}

/// Hands `resolved`'s payload to its record `made`, moved, never copied (rules 11 and 51): the
/// bytes stay in `Global`, where the crate's resolution made them, until the batch's answer is
/// written. A copy into the task's frame bounded the record by the frame: `core`'s payload,
/// 76,367,791 bytes, against a 64 MiB frame, failed `core` and left every crate above it
/// unchecked (2026-11-16 23:11). A crate's record is answered once a command; a second answer
/// finds the payload gone (a written one is never empty: [`sections::write`] puts its head
/// first) and is refused (rule 3), never answered with an empty record.
pub(crate) fn hand_payload(resolved: &mut Resolved, made: &mut Made<'_>) -> Result<(), CliError> {
    if resolved.payload.is_empty() {
        return Err(CliError::Text { what: "a crate's `CrateScope` record answered twice this command: its payload went to the first answer (names/scope.rs `hand_payload`)" });
    }
    let payload = core::mem::replace(&mut resolved.payload, blaze_own::Vec::new_in(Global));
    made.hand(payload)?;
    // Its expansion records with it, moved: the directory in the payload names them, so they
    // go to the store after it (engine_store.rs `put_all`).
    made.hand_extras(core::mem::replace(&mut resolved.expansions, crate::work::Extras::none()))
}

#[cfg(test)]
mod tests {
    use super::sysroot_given;

    std::thread_local! {
        pub(super) static SOLVES: core::cell::Cell<usize> = const { core::cell::Cell::new(0) };
    }

    #[test]
    fn bodies_keeps_module_payload_and_only_resolves_again_for_held_items() {
        use blaze_scope::surface::BlockScopes;
        use bstd::fs::{Content, Durable};
        use bstd::io::{Io, Limits, SimWorld};
        use bstd::path::Path;

        for (src, held) in [
            ("#![no_core]\npub fn outer() { let _ = 1; }\n", false),
            ("#![no_core]\npub fn outer() { struct Local; let _ = Local; }\n", true),
        ] {
            let io = Io::simulated(SimWorld::new(41, Limits::USUAL));
            let cx = io.cx(bstd::test::BUDGET, 4 << 20).expect("context");
            let root = io.fs().expect("fs").root();
            root.publish(&cx, &Path::new("lib.rs").expect("path"), Content::bytes(src.as_bytes()), Durable::No).expect("source");
            let clock = io.clock().expect("clock");
            let run = |block_scopes, expected: usize| {
                let job = super::ScopeJob {
                    workers: core::num::NonZeroU32::MIN,
                    kept: blaze_own::testing::heap().shared(),
                    at: 0,
                    member: true,
                    input: super::CrateInput {
                        key: super::CrateItemKey(blaze_ids::ContentId::of("d189-test-crate", b"demo")),
                        name: "demo",
                        root: "/0/lib.rs",
                        shown_from: "/0/",
                        edition: blaze_surface::Edition::E2021,
                        features: &[], deps: &[], cfg: &[],
                        implicit: blaze_unit_graph::Implicit {
                            std: blaze_unit_graph::StdIs::Rust,
                            prelude: blaze_unit_graph::Prelude::Rust(edition::Edition::Edition2021),
                            proc_macro: false,
                            entry: false,
                        },
                        script: None,
                    },
                    deps: &[],
                    sysroot: super::Sysroot::default(),
                    packs: crate::job_texts::Packs::Open(&[]),
                    outlined: None,
                    corrected: &[],
                    env: None,
                    procs: None,
                    oracle: super::NamesOracle::Off,
                    clock: &clock,
                    board: None,
                    block_scopes,
                };
                let frame = super::Frame::with_reserve(super::SCOPE_FRAME, super::Tag::Nameres).expect("scope frame");
                SOLVES.with(|count| count.set(0));
                let (answer, _) = super::resolve(&cx, &root, &job, &frame);
                SOLVES.with(|count| assert_eq!(count.get(), expected, "{block_scopes:?}: {src}"));
                match answer {
                    super::Resolution::Made { resolved, ok, d189, .. } => {
                        assert!(ok, "{:?}", resolved.failed);
                        (resolved, d189)
                    }
                    super::Resolution::Need(keys) => panic!("unexpected dependency count {}", keys.len()),
                    super::Resolution::Stale(path) => panic!("unexpected stale source {path}"),
                    super::Resolution::Panicked { words, .. } => panic!("{words}"),
                }
            };
            let (baseline, none) = run(BlockScopes::Modules, 1);
            assert!(none.is_none());
            let (actual, sidecar) = run(BlockScopes::Bodies, if held { 2 } else { 1 });
            assert_eq!(sidecar.expect("D189").held_count, u32::from(held));
            assert_eq!(actual.payload.as_slice(), baseline.payload.as_slice());
            assert_eq!(actual.out, baseline.out);
        }
    }

    /// The real shelf's rows as the cutter writes them (blaze_toolchain::implied
    /// `crate_facts`): `core` (`#![no_core]`) names nothing; `alloc` (`#![no_std]`) core; `std`
    /// (itself `#![no_std]`) alloc and core; bstd (`cfg_attr(not(test), no_std)`, `extern
    /// crate alloc` in its root, `extern crate std;` in `mod rt`: blaze-std rt.rs) core, alloc
    /// and std, and its crate `blaze_ids` (std's prelude: `Vec<u64>`) core and std, edges
    /// written in its row though its manifest lists neither. A toolchain crate is given what
    /// its row names: blaze_ids std, and bstd std too (the Rust Reference, "Extern crate
    /// declarations": the item asks for its crate in whatever module it is written, binding
    /// the name there; `#![no_std]` only keeps `std` out of the extern prelude); a program
    /// crate (`app`) every sysroot crate. Before the cutter read every module file, bstd's row
    /// named no std, its `extern crate std;` bound nothing, and hello world's `blaze run`
    /// refused `std::thread::ThreadId` in `rt` NotFound (2026-11-17). CONTROL: runner 5's
    /// closure walk gave a toolchain crate the target sysroot whatever its row said. Prints
    /// `sysroot given: bstd [true, true, true, false], blaze_ids [true, false, true, false], app [true, true, true, true]`.
    #[test]
    fn a_toolchain_crate_is_given_what_its_row_names() {
        // World indexes: 0 core, 1 alloc, 2 std, 3 proc_macro, 4 bstd, 5 blaze_ids, 6 app (a program crate).
        let deps: [&[(&str, usize)]; 7] = [
            &[],
            &[("core", 0)],
            &[("alloc", 1), ("core", 0)],
            &[("core", 0), ("std", 2)],
            &[("alloc", 1), ("blaze_ids", 5), ("core", 0), ("std", 2)],
            &[("core", 0), ("std", 2)],
            &[],
        ];
        let all = [Some(0), Some(1), Some(2), Some(3), Some(4)];
        let given = |at: usize| sysroot_given(at != 6, at, all, deps[at]);
        assert_eq!(given(0), [false, false, false, false, false], "core");
        assert_eq!(given(1), [true, false, false, false, false], "alloc");
        assert_eq!(given(2), [true, true, false, false, false], "std: never itself");
        assert_eq!(given(3), [true, false, true, false, false], "proc_macro: never itself");
        assert_eq!(given(4), [true, true, true, false, false], "bstd: its row names std, for `extern crate std;` in `mod rt`");
        assert_eq!(given(5), [true, false, true, false, false], "blaze_ids: its row names std");
        assert_eq!(given(6), [true, true, true, true, true], "a program crate: every sysroot crate");
        println!("sysroot given: bstd {:?}, blaze_ids {:?}, app {:?}", given(4), given(5), given(6));
    }

    /// A crate's payload larger than its task's frame is handed to its record, not copied: the
    /// record reads the payload's exact bytes at the address its resolution made them, the
    /// frame grew by 0, and a second answer of the crate is refused, never answered empty.
    /// CONTROL: the copy this replaced (`made.payload.extend_from_slice`) panics here, the frame
    /// refusing the payload's bytes as `core`'s 64 MiB task frame refused its 76 MB
    /// (2026-11-16 23:11); a copy into `Global` instead fails the address check. Prints
    /// `scope payload lent: 1048576 bytes, frame grew by 0`.
    #[test]
    fn a_scope_payload_larger_than_the_task_frame_is_handed_not_copied() {
        use bstd::mem::{Frame, Tag};
        use std::alloc::Global;
        const FRAME: usize = 64 << 10;
        const LEN: usize = 1 << 20;
        let bytes: std::vec::Vec<u8> = (0..LEN).map(|i| (i * 31 % 251) as u8).collect();
        let payload = blaze_own::Vec::from_slice_in(&bytes, Global);
        let at = payload.as_ptr();
        let mut resolved = super::Resolved {
            payload,
            out: blaze_ids::ContentId([7; 32]),
            files: std::vec::Vec::new(),
            absent: std::vec::Vec::new(),
            data: std::vec::Vec::new(),
            findings: blaze_own::Vec::new_in(blaze_own::testing::heap().shared()),
            left_package: blaze_own::Vec::new_in(Global),
            failed: None,
            failed_calls: blaze_own::Vec::new_in(Global),
            module_missing: blaze_own::Vec::new_in(blaze_own::testing::heap().shared()),
            test_marks: blaze_own::Vec::new_in(Global),
            expansions: crate::work::Extras::none(),
            used_dep_prefixes: None,
        };
        let frame = Frame::with_reserve(FRAME, Tag::Other).expect("a test frame");
        assert!(LEN > frame.reserved(), "the payload ({LEN} bytes) is larger than the frame ({} bytes)", frame.reserved());
        let name = blaze_drive::Name::unit_graph();
        let mut made = crate::work::Made::new_in(name, &frame);
        let before = frame.used();
        super::hand_payload(&mut resolved, &mut made).expect("the payload handed");
        let grew = frame.used() - before;
        assert!(made.payload_bytes().unwrap() == &bytes[..], "the record reads the payload's exact bytes");
        assert_eq!(made.payload_bytes().unwrap().as_ptr(), at, "the record reads the payload where it was made: it was copied");
        assert_eq!(grew, 0, "the task's frame grew by the payload");
        let mut again = crate::work::Made::new_in(name, &frame);
        match super::hand_payload(&mut resolved, &mut again) {
            Err(crate::CliError::Text { .. }) => {}
            Err(other) => panic!("a second answer of the crate was refused otherwise: {other}"),
            Ok(()) => panic!("a second answer of the crate was not refused"),
        }
        assert!(again.payload_bytes().unwrap().is_empty(), "a refused answer holds no payload");
        println!("scope payload lent: {} bytes, frame grew by {grew}", made.payload_bytes().unwrap().len());
    }
}
