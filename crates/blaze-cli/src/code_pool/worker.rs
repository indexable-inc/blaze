//! THE ONE canonical [`Maker`] construction home and persistent per-epoch worker loops for
//! `blaze-cli` (Rules 11, 14, 18, 20, 30, 51, 74).
//!
//! Every production `Maker::of_start` in `blaze-cli` lives in [`construct_maker_of_start`]
//! inside this module, sealed behind [`PoolGrant`]. This module provides:
//!
//! - [`SerialMaker`]: coordinator-side single-threaded maker sealed over [`PoolGrant`].
//! - [`WorkerSource`] + [`RunCratesSource`]: shared source abstraction for `build/walk`,
//!   `own_process`, and `native_module_compile`.
//! - [`run_walk_worker_loop`]: Tier-0 batch-walk / JIT compile worker with `WorkerEpochBudget`,
//!   `TileTyping` + `reader_persisting`, `BZAIR01` writeback, `BLZLIR03` side-car capture,
//!   deferred `Maker::verify`, worker-side BLAKE3 hashing, `ActiveWorkerSlots`, and warm-epoch
//!   panic isolation (Rule 20).
//! - [`run_tier_up_worker_loop`]: persistent per-epoch Tier-1 opt worker reusing one `L1TileArena` +
//!   `NamesRecords` + `Maker` across all `LowerAndOptimize` jobs within an epoch (fixing the
//!   58× per-job `Maker` rebuild bug), with lazy initialization so `FromCachedLir`-only runs
//!   allocate zero front-end state.
//! - [`run_suite_worker_loop`]: multi-suite worker for `test_drive` and `test_bins`, maintaining
//!   LRU-bounded `(SuiteId, MakerKind)` resident makers with `MakerStart::Direct` retargeting,
//!   [`SuiteFront`] sharing, refusal enrichment, adaptive frame resets, and warm-frame panic
//!   retry.

#[path = "tile_worker.rs"]
mod tile_worker;

use core::alloc::Allocator;
use core::cell::Cell;
use core::fmt::{self, Write as _};
use core::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use core::time::Duration;

use blaze_build::l1_tile::L1TileArena;
use blaze_code::record::Symbol as CodeSymbol;
use blaze_engine::code_pool::Worker;
use blaze_ladder::body_ids::{
    EntryBuffer, LocalEnclosers, Make, Order, RowKind, WalkError,
};
use blaze_ladder::code_records::reads::Verdict;
use blaze_ladder::code_records::{Builder, CodeKey, PolyCanonicalArtifact, content_key};
use blaze_ladder::front2::buckets::ShelfSource;
use blaze_ladder::front2::program::WorldImage;
use blaze_ladder::front2::program::lazy::world::SharedWorld;
use blaze_ladder::front2::program::lazy::{
    BackingHeadsHandle, BackingPolyCodeHandle, SharedLazyFront, SharedLazyFrontHandle,
};
use blaze_ladder::front2::index::IndexIn;
use blaze_ladder::front2::source::Records;
use blaze_ladder::front2::program::lazy::typed::TileTyping;
use blaze_ladder::run::closure::{EpochReset, WorkerEpochBudget};
use blaze_ladder::run::make_one::export_lto::{ExportLtoMachine, LtoProducerId};
use blaze_ladder::run::make_one::{
    EmitMode, InstanceShown, LoweringCounts, MakeSizes, MakeWatch, Maker, NamesRecords,
    RecordsProgram, Typing,
};
use blaze_ladder::run::special::{MakerKind, MakerStart};
use blaze_ladder::run::RunError;
use blaze_launch::Slot;
use blaze_mem::Arena;
use blaze_own::{Alloc, CachePadded, Heap, SharedAlloc, String, Vec};
use blaze_run::jit_sched::TierUpWorkerId;
use blaze_typeck::ItemKey;
use bstd::cx::Cx;
use bstd::fs::{Dir, ReadWrite};
use bstd::mem::Frame;
use bstd::procs::WakePipe;
use bstd::sync::PublishOnce;
use bstd::sync::chan::{OwnedChan, RecvError, SendError};

use crate::body_types::TreesSeen;
use crate::engine_body_record::{SnapshotTyped, SyncTypedFrom, WorkerTypedBatch};
use crate::job_texts::Procs;
use crate::code_pool::progress::ActiveWorkerSlots;
use crate::run_ids::Runnable;
use crate::run_names::{RunCrates, names_in};
use crate::run_parent::{CodeRefusal, CrossedSite, MOST_REFUSAL_WORDS};
use crate::test_loop::SuiteId;

use super::permit::PoolGrant;
use super::procs::{PROCS_WAIT, PoolClock, ProcsSide, WorkerProcsClient, WorkerProcsRelay};
use super::body_cache::{
    BlzlirBodyCache, DepBodyIrPool, DepBodyIrRecord, DepBodyIrWriteback, LirKeyCtx, MAX_DEP_AIR_ATTEMPTED,
    capture_built_lir_in, compile_blzlir_to_opt_with_cache_in,
};

/// Default per-suite resident maker cap on multi-suite test/bin workers (Rule 18).
pub(crate) const SUITE_WORKER_MOST_MAKERS: usize = 2;

/// Soft frame reset threshold for multi-suite workers (256 MiB).
const SUITE_FRAME_RESET_AT: usize = 256 << 20;
/// Lower frame reset threshold after LRU suite eviction (64 MiB).
const SUITE_FRAME_EVICT_RESET_AT: usize = 64 << 20;
/// Adaptive cold-baseline hard ceiling for multi-suite workers (3 GiB).
const SUITE_FRAME_HARD_RESET_AT: usize = 3 << 30;
/// Warm bytes kept across multi-suite worker frame resets (16 MiB).
const SUITE_FRAME_KEEP: usize = 16 << 20;

// ---------------------------------------------------------------------------
// THE ONE `Maker::of_start` site in `blaze-cli` (sealed via `PoolGrant`)
// ---------------------------------------------------------------------------

/// THE ONE canonical [`Maker`] constructor in `blaze-cli`, gated by [`PoolGrant`].
///
/// Every worker pool (walk, Tier-0 JIT, Tier-1 opt, multi-suite test/bins, native self-compile)
/// and every coordinator [`SerialMaker`] flows through this single site.
#[expect(
    clippy::too_many_arguments,
    reason = "single canonical Maker construction site combining names, entry, start, typing, builder, watch, shared front, LTO mode, and overrides"
)]
pub(in crate::code_pool) fn construct_maker_of_start<'n, G, T>(
    names: NamesRecords<'n>,
    entry: Option<ItemKey>,
    start: MakerStart,
    typing: T,
    builder: &Builder,
    watch: Option<MakeWatch<'n>>,
    shared_front: Option<SharedLazyFrontHandle>,
    lto_lir: Option<(ExportLtoMachine, EmitMode, SharedAlloc<'static>)>,
    export_override_crates: Option<&[usize]>,
    tables: Alloc<'static>,
    world: Option<WorldImage<'n>>,
) -> Maker<'n, PoolGrant<G>, T>
where
    T: Typing<RecordsProgram<'n>>,
{
    let mut maker = match world {
        Some(WorldImage::Framed(view)) => {
            Maker::of_start_with_world(names, entry, start, typing, builder, watch, tables, view)
        }
        Some(WorldImage::Live(view)) => {
            Maker::of_start_with_world(names, entry, start, typing, builder, watch, tables, view)
        }
        None => Maker::of_start(names, entry, start, typing, builder, watch, tables),
    };
    if let Some(sf) = shared_front {
        maker.share_front(sf);
    }
    if let Some((machine, mode, shared)) = lto_lir {
        match mode {
            EmitMode::LirOnly => maker.enable_lto_lir_only(machine, shared),
            EmitMode::Full => maker.enable_lto_lir_capture(machine, shared),
        }
    }
    if let Some(overrides) = export_override_crates {
        maker.set_export_override_crates(overrides);
    }
    maker
}

/// Sealed single-threaded [`Maker`] handed to coordinator / serial callers via
/// [`super::CodePool::serial_maker`].
///
/// Implements [`Make`] over the caller's own `Copy` proof `G` by sealing it into [`PoolGrant<G>`]
/// internally, keeping `Maker::of_start` / `Maker::of_roots` unreachable outside `code_pool`.
pub(crate) struct SerialMaker<'n, G, T: Typing<RecordsProgram<'n>>> {
    inner: Maker<'n, PoolGrant<G>, T>,
}

impl<'n, G, T> SerialMaker<'n, G, T>
where
    T: Typing<RecordsProgram<'n>>,
{
    #[inline]
    pub(in crate::code_pool) fn new(inner: Maker<'n, PoolGrant<G>, T>) -> Self {
        Self { inner }
    }

    /// Read-only borrow of the underlying [`Maker`] (e.g. for symbol formatting).
    #[inline]
    pub(crate) fn as_maker(&self) -> &Maker<'n, PoolGrant<G>, T> {
        &self.inner
    }

    #[inline]
    pub(crate) fn prepare_local(&mut self, locals: &[ItemKey], enclosers: &[ItemKey]) {
        self.inner.prepare_local(locals, enclosers);
    }

    #[inline]
    pub(crate) fn enable_lto_lir_only(
        &mut self,
        machine: ExportLtoMachine,
        shared: SharedAlloc<'static>,
    ) {
        self.inner.enable_lto_lir_only(machine, shared);
    }

    #[inline]
    pub(crate) fn take_captured_lir(&mut self) -> Option<Vec<u8, SharedAlloc<'static>>> {
        self.inner.take_captured_lir()
    }

    #[inline]
    pub(crate) fn take_last_make(&mut self) -> Option<MakeSizes> {
        self.inner.take_last_make()
    }

    #[inline]
    pub(crate) fn lowering_counts(&self) -> LoweringCounts {
        self.inner.lowering_counts()
    }

    #[inline]
    pub(crate) fn typing(&self) -> &T {
        self.inner.typing()
    }

    #[inline]
    pub(crate) fn program(&self) -> Option<&RecordsProgram<'n>> {
        self.inner.program()
    }

    #[inline]
    pub(crate) fn records(&self) -> &'n Records<'n> {
        self.inner.records()
    }

    #[inline]
    pub(crate) fn encode_air_in<A: Allocator + Copy>(
        &mut self,
        item: ItemKey,
        alloc: A,
    ) -> Option<Vec<u8, A>> {
        self.inner.encode_air_in(item, alloc)
    }

    #[inline]
    pub(crate) fn instance_shown(&self, tabled: ItemKey, name: &[u8]) -> Option<InstanceShown> {
        self.inner.instance_shown(tabled, name)
    }

    #[inline]
    pub(crate) fn site_shown(&self, item: ItemKey, site: u32) -> Option<(&'n str, u32, u32)> {
        self.inner.site_shown(item, site)
    }

    #[inline]
    pub(crate) fn made_for(&self) -> MakerKind {
        self.inner.made_for()
    }

    #[inline]
    pub(crate) fn set_direct_entry(&mut self, entry: Option<ItemKey>, start: MakerStart) -> bool {
        self.inner.set_direct_entry(entry, start)
    }

    #[inline]
    pub(crate) fn set_emit_mode(&mut self, mode: EmitMode) {
        self.inner.set_emit_mode(mode);
    }

    #[inline]
    pub(crate) fn make_order(
        &mut self,
        order: Order,
        grant: &G,
        name: &[u8],
        entry: &mut EntryBuffer<'_>,
    ) -> Result<(), WalkError<RunError>>
    where
        G: Copy,
    {
        let sealed = PoolGrant::wrap(*grant);
        order.make(&mut self.inner, &sealed, name, entry)
    }

    #[inline]
    pub(crate) fn capture_blzlir_in<B: Allocator>(
        &mut self,
        grant: &G,
        tabled: ItemKey,
        name: &[u8],
        machine: ExportLtoMachine,
        scratch_frame: &mut Frame,
        out: &mut Vec<u8, B>,
    ) -> bool
    where
        G: Copy,
    {
        let sealed = PoolGrant::wrap(*grant);
        scratch_frame.reset();
        capture_built_lir_in(&mut self.inner, &sealed, tabled, name, machine, scratch_frame, out)
    }
}

impl<'n, G, T> Make for SerialMaker<'n, G, T>
where
    G: Copy,
    T: Typing<RecordsProgram<'n>>,
{
    type Error = RunError;
    type Grant = PoolGrant<G>;

    fn make(
        &mut self,
        grant: &Self::Grant,
        tabled: ItemKey,
        name: &[u8],
        entry: &mut EntryBuffer<'_>,
    ) -> Result<(), Self::Error> {
        self.inner.make(grant, tabled, name, entry)
    }

    fn make_static(
        &mut self,
        grant: &Self::Grant,
        item: ItemKey,
        entry: &mut EntryBuffer<'_>,
    ) -> Result<(), Self::Error> {
        self.inner.make_static(grant, item, entry)
    }

    fn make_thread_local(
        &mut self,
        grant: &Self::Grant,
        item: ItemKey,
        entry: &mut EntryBuffer<'_>,
    ) -> Result<(), Self::Error> {
        self.inner.make_thread_local(grant, item, entry)
    }

    fn take_poly_artifact(&mut self) -> Option<blaze_ladder::code_records::PolyCanonicalArtifact> {
        self.inner.take_poly_artifact()
    }

    fn set_checked_body_digest(&mut self, digest: Option<blaze_ids::ContentId>) {
        self.inner.set_checked_body_digest(digest);
    }

    fn verify(
        &mut self,
        tabled: ItemKey,
        name: &[u8],
        entry: &[u8],
    ) -> Result<Option<Verdict>, Self::Error> {
        self.inner.verify(tabled, name, entry)
    }

    fn verify_keyed(
        &mut self,
        key: CodeKey,
        under: CodeKey,
        tabled: ItemKey,
        name: &[u8],
        entry: &[u8],
    ) -> Result<Option<Verdict>, Self::Error> {
        self.inner.verify_keyed(key, under, tabled, name, entry)
    }

    fn verify_pinned(
        &mut self, key: CodeKey, under: CodeKey, tabled: ItemKey, name: &[u8], entry: &[u8],
        proof: Option<blaze_tier::record::VerifiedRecordBytes<'_>>,
    ) -> Result<Option<Verdict>, Self::Error> {
        self.inner.verify_pinned(key, under, tabled, name, entry, proof)
    }
}

// ---------------------------------------------------------------------------
// Error / Refusal Crossing (one home shared by all 5 worker pools)
// ---------------------------------------------------------------------------

pub(in crate::code_pool) fn shared_fmt(
    args: fmt::Arguments<'_>,
    alloc: SharedAlloc<'static>,
) -> String<SharedAlloc<'static>> {
    let mut s = String::new_in(alloc);
    if write!(s, "{args}").is_err() {
        s.push_str(" [code_pool diagnostic formatting failed]");
    }
    s
}

struct CappedWords {
    into: String<SharedAlloc<'static>>,
}

impl fmt::Write for CappedWords {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        let room = MOST_REFUSAL_WORDS.saturating_sub(self.into.len());
        if text.len() <= room {
            return self.into.try_push_str(text).map_err(|_| fmt::Error);
        }
        self.into.try_push_str(bstd::safety::truncate_utf8(text, room)).map_err(|_| fmt::Error)?;
        Err(fmt::Error)
    }
}

fn capped_words(
    shown: &dyn fmt::Display,
    alloc: SharedAlloc<'static>,
    whole: &mut bool,
) -> String<SharedAlloc<'static>> {
    let mut words = CappedWords { into: String::new_in(alloc) };
    if write!(words, "{shown}").is_err() {
        *whole = false;
    }
    words.into
}

fn refused_byte(why: &RunError) -> u32 {
    use blaze_ladder::front2::program::Front2Refusal;
    if let RunError::Build { range, .. } = why {
        range.map_or(0, |range| range.start)
    } else if let RunError::NotBuilt { refusal, .. } = why {
        refused_byte(refusal)
    } else if let RunError::Front2(Front2Refusal::Literal { range, .. }) = why {
        range.start
    } else {
        0
    }
}

/// Converts a non-`Send` [`WalkError<RunError>`] into a bounded, `Send` [`CodeRefusal`] for
/// crossing from any worker thread back to the coordinator, preserving exact scope sorting
/// (`Scope::One` vs `Scope::Suite`) and source-byte attribution.
pub(crate) fn cross_walk_error(
    why: WalkError<RunError>,
    alloc: SharedAlloc<'static>,
) -> CodeRefusal {
    let mut whole = true;
    let walk = capped_words(&why, alloc, &mut whole);
    let cause = if let WalkError::Make { why, .. } = &why {
        if let RunError::Build { error, .. } = why {
            Some(capped_words(error, alloc, &mut whole))
        } else {
            Some(capped_words(why, alloc, &mut whole))
        }
    } else {
        None
    };
    let at = if why.scope() == blaze_ladder::scope::Scope::Suite {
        None
    } else {
        match &why {
            WalkError::Make { tabled, why } | WalkError::Verify { tabled, why } => {
                Some((*tabled, refused_byte(why)))
            }
            WalkError::NoBody { tabled }
            | WalkError::NoCrateFact { tabled, .. }
            | WalkError::Name { tabled, .. }
            | WalkError::NameTooLarge { tabled, .. }
            | WalkError::ArenaFull { tabled, .. }
            | WalkError::RecursionLimit { tabled, .. } => Some((*tabled, 0)),
            WalkError::Making { .. }
            | WalkError::NotBegun { .. }
            | WalkError::TwoTabled { .. }
            | WalkError::Store(_)
            | WalkError::Entry { .. }
            | WalkError::Unverified { .. }
            | WalkError::Cap { .. } => None,
        }
    };
    CodeRefusal { at, cause, walk, instance: None, site: None, whole }
}

/// Constructs a typed [`CodeRefusal`] for an isolated worker panic (Rule 20).
pub(crate) fn panicked_refusal(
    tabled: Option<ItemKey>,
    msg: fmt::Arguments<'_>,
    alloc: SharedAlloc<'static>,
) -> CodeRefusal {
    let mut whole = true;
    let walk = capped_words(&msg, alloc, &mut whole);
    CodeRefusal {
        at: tabled.map(|item| (item, 0)),
        cause: None,
        walk,
        instance: None,
        site: None,
        whole,
    }
}

struct ShownInstance<'a>(&'a InstanceShown);

impl fmt::Display for ShownInstance<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.0.item)?;
        if let Some(args) = &self.0.args {
            write!(f, " {args}")?;
        }
        Ok(())
    }
}

fn enrich_refusal_from_maker<'n, G, T>(
    maker: &Maker<'n, PoolGrant<G>, T>,
    tabled: ItemKey,
    name: &[u8],
    refusal: &mut CodeRefusal,
) where
    T: Typing<RecordsProgram<'n>>,
{
    let alloc = *refusal.walk.allocator();
    let mut whole = refusal.whole;
    if let Some(shown) = maker.instance_shown(tabled, name) {
        refusal.instance = Some(capped_words(&ShownInstance(&shown), alloc, &mut whole));
    }
    if let Some((file, line, column)) = refusal.at.and_then(|(item, byte)| maker.site_shown(item, byte))
    {
        refusal.site =
            Some(CrossedSite { file: capped_words(&file, alloc, &mut whole), line, column });
    }
    refusal.whole = whole;
}

// ---------------------------------------------------------------------------
// Core Request / Outcome / Source abstractions
// ---------------------------------------------------------------------------

/// Typed failure returned when a worker epoch cannot initialize its `NamesRecords` / `Typing`
/// (Rule 19).
#[derive(Debug)]
pub(crate) struct WorkerInitError {
    pub message: String<SharedAlloc<'static>>,
}

impl WorkerInitError {
    #[inline]
    pub(crate) fn of(message: String<SharedAlloc<'static>>) -> Self {
        Self { message }
    }
}

impl fmt::Display for WorkerInitError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.message.as_str())
    }
}

impl core::error::Error for WorkerInitError {}

/// Per-epoch front-end parts produced by [`WorkerSource::open_epoch`] and handed to
/// [`construct_maker_of_start`] inside `code_pool::worker`.
pub(crate) struct WorkerEpochParts<'w, T> {
    pub names: NamesRecords<'w>,
    pub typing: T,
}

/// Source of per-epoch `NamesRecords`, `Typing`, builder settings, and optional AIR
/// writeback for single-program worker pools (`build/walk`, `own_process`, `native_module_compile`).
///
/// Implementors never call `Maker::of_start` or `Maker::of_roots` directly: they return
/// [`WorkerEpochParts`], and `code_pool::worker` constructs the sealed [`Maker`].
pub(crate) trait WorkerSource: Sync {
    type Grant: Copy + Send + 'static;
    type Typing<'w>: Typing<RecordsProgram<'w>> + 'w
    where
        Self: 'w;
    type PendingBatch: Send + 'static;

    fn open_epoch<'w>(
        &'w self,
        worker: usize,
        wcx: &'w Cx,
        frame: &'w Frame,
        shared_front: &SharedLazyFrontHandle,
        procs: Procs<'w>,
    ) -> Result<WorkerEpochParts<'w, Self::Typing<'w>>, WorkerInitError>;

    fn builder(&self) -> &Builder;
    fn maker_entry(&self) -> Option<ItemKey>;
    fn maker_start(&self) -> MakerStart;

    fn world_image(&self) -> Option<WorldImage<'_>> {
        self.shared_world().map(SharedWorld::image)
    }

    fn shared_world(&self) -> Option<&SharedWorld<'_>> {
        None
    }

    fn make_watch(&self) -> Option<MakeWatch<'static>> {
        Some(MakeWatch::silent())
    }

    fn lto_lir_mode(&self) -> Option<(ExportLtoMachine, EmitMode)> {
        None
    }

    fn export_override_crates(&self) -> Option<&[usize]> {
        None
    }

    fn epoch_budget(&self) -> WorkerEpochBudget {
        WorkerEpochBudget::EXPORT_DEFAULT
    }

    fn take_pending<'w>(&self, _typing: &Self::Typing<'w>) -> Option<Self::PendingBatch>
    where
        Self: 'w,
    {
        None
    }

    fn maybe_encode_dep_body_ir<'w>(
        &self,
        _maker: &mut Maker<'w, PoolGrant<Self::Grant>, Self::Typing<'w>>,
        _tabled: ItemKey,
        _shared: SharedAlloc<'static>,
    ) -> Option<DepBodyIrRecord>
    where
        Self: 'w,
    {
        None
    }
}

/// Pre-fetched inputs for computing a row's `built_lir_cache_key` BLAKE3 hash off the
/// coordinator thread (Rules 16, 21).
pub(crate) struct LirKeySpec {
    pub producer_digest: LtoProducerId,
    pub machine: ExportLtoMachine,
    pub symbol: [u8; 32],
    pub body_key: [u8; 32],
    pub reads: Vec<blaze_ladder::body_ids::Read, SharedAlloc<'static>>,
}

impl LirKeySpec {
    fn as_ctx(&self) -> LirKeyCtx<'_> {
        LirKeyCtx {
            producer_digest: self.producer_digest,
            machine: self.machine,
            symbol: CodeSymbol(self.symbol),
            body_key: self.body_key,
            reads: self.reads.as_slice(),
        }
    }
}

/// Cached store entry whose read-list verification (`Maker::verify`) was deferred onto a
/// parallel worker (Rule 16).
pub(crate) struct VerifyCandidate {
    pub key: CodeKey,
    pub under: CodeKey,
    pub entry_bytes: Vec<u8, SharedAlloc<'static>>,
}

/// Explicit worker-side verification directive for [`CompileRequest`].
///
/// Replaces `Option<VerifyCandidate>` (Rule 3, Rule 54) so no caller can silently pass `None` and
/// force serial verification onto the single coordinator thread: callers must explicitly declare
/// either a store [`WorkerVerify::CacheMiss`] or a [`WorkerVerify::Deferred`] candidate for the
/// parallel worker to verify before compiling.
pub(crate) enum WorkerVerify {
    /// Store lookup missed: compile directly on the worker.
    CacheMiss,
    /// Store lookup found a cached entry whose read-list verification is offloaded to the worker.
    Deferred(VerifyCandidate),
}

/// One unit of Tier-0 compilation or deferred verification dispatched to a `code_pool` worker.
pub(crate) struct CompileRequest<G> {
    pub row: usize,
    pub symbol: [u8; 32],
    pub order: Order,
    pub proof: G,
    pub name: Vec<u8, SharedAlloc<'static>>,
    pub enclosers: LocalEnclosers,
    pub lir_key_spec: Option<LirKeySpec>,
    pub verify: WorkerVerify,
    pub code_flight: Option<(std::path::PathBuf, CodeKey, bool)>,
}

/// Successful completion of one [`CompileRequest`].
pub(crate) enum CompileSuccess {
    /// Deferred `Maker::verify` returned `Verdict::Holds`: coordinator records `(key, under)`.
    VerifiedHit { key: CodeKey, under: CodeKey },
    /// Row was lowered and compiled (store miss or stale after deferred verify).
    Made(Vec<u8, SharedAlloc<'static>>),
}

/// Typed failure of one [`CompileRequest`] (Rule 20).
pub(crate) enum CompileError {
    /// Item-scoped refusal (`Scope::One`), crossed safely with optional formatted instance/site.
    Refused(CodeRefusal),
    /// Per-item worker panic caught via `catch_unwind`, carrying the exact panic signature.
    Panicked(String<SharedAlloc<'static>>),
    /// Fatal / suite-scoped failure (`Scope::Suite`), naming what and where.
    Fatal(String<SharedAlloc<'static>>),
}

/// Completed Tier-0 work item returned from a `code_pool` worker to its coordinator.
pub(crate) struct CompileOutcome<B = ()> {
    pub row: usize,
    pub symbol: [u8; 32],
    pub result: Result<CompileSuccess, CompileError>,
    pub adopted_handoff: bool,
    pub pending: Option<B>,
    pub lir_bytes: Option<Vec<u8, SharedAlloc<'static>>>,
    /// Sorted normal-block direct callees from this Tier-0 make, when available.
    pub wave_calls: Option<Vec<[u8; 32], SharedAlloc<'static>>>,
    /// Publish only after the coordinator accepts this result with `Walk::finish`.
    pub poly_artifact: Option<blaze_ladder::code_records::PolyCanonicalArtifact>,
    pub content_key: Option<CodeKey>,
    pub built_lir_key: Option<[u8; 32]>,
    pub dep_body_ir: Option<DepBodyIrRecord>,
    /// Hits for this job alone, even when the worker keeps its maker across jobs.
    pub quotient_hits: u64,
    pub make_ns: u64,
    pub verify_ns: u64,
    pub sizes: Option<MakeSizes>,
}

pub(in crate::code_pool) struct WorkerDone<B> {
    pub worker: usize,
    pub outcome: CompileOutcome<B>,
}

/// Tier-1 opt optimization work item dispatched to a persistent per-epoch Tier-1 worker.
pub(crate) enum TierUpWork<'t, G> {
    /// Fast path: compile a pre-cached `BLZLIR03` byte slice directly to opt machine code
    /// without touching `NamesRecords` or `Maker`.
    FromCachedLir {
        slot: Slot,
        symbol: [u8; 32],
        base_key: [u8; 32],
        blzlir_bytes: &'t [u8],
    },
    /// Lower `(tabled, name)` through the worker's persistent per-epoch `Maker` to `BLZLIR03`,
    /// then compile to opt machine code.
    LowerAndOptimize {
        slot: Slot,
        symbol: [u8; 32],
        base_key: [u8; 32],
        tabled: ItemKey,
        name: Vec<u8, SharedAlloc<'static>>,
        proof: G,
        enclosers: LocalEnclosers,
        lir_cas_key: Option<[u8; 32]>,
    },
}

/// Zero-frontend Tier-1 opt work item for [`CachedLirTierPool`] (`FromCachedLir` only).
pub(crate) struct CachedLirWork<'t> {
    pub slot: Slot,
    pub symbol: [u8; 32],
    pub base_key: [u8; 32],
    pub blzlir_bytes: &'t [u8],
}

/// Completed Tier-1 opt tier-up outcome returned to the JIT coordinator.
#[derive(Clone, Copy)]
pub(crate) struct TierUpOutcome<'t> {
    pub worker: TierUpWorkerId,
    pub slot: Slot,
    pub symbol: [u8; 32],
    pub base_key: [u8; 32],
    pub compiled: Option<([u8; 32], &'t [u8])>,
    pub built_lir: Option<([u8; 32], &'t [u8])>,
    /// Deterministic sorted `(callee_symbol, blzlir_digest)` pairs for every callee spliced into
    /// this opt record by `inline_guided_with_cache` (Rule 21 cache-key inputs).
    pub inlined_callees: &'t [([u8; 32], [u8; 32])],
    /// Interrupted by shutdown, worker failure or panic. Persist any captured
    /// LIR, but never cache a transient failure as a permanent no-tierup.
    pub cancelled: bool,
}

/// Lock-free sharded append-and-drain collector for program `BZAIR01` CAS keys observed on worker
/// threads (`0` locks on both `record` and concurrent `drain`; Rules 11, 12, 18).
const HIT_AIR_LANES: usize = 16;
const HIT_AIR_CHUNK_SHIFT: u32 = 4;
const HIT_AIR_CHUNKS: usize = 14;

struct HitProgramAirLane {
    written: CachePadded<AtomicUsize>,
    drained: CachePadded<AtomicUsize>,
    chunks: [PublishOnce<Vec<PublishOnce<blaze_cas::Key>, SharedAlloc<'static>>>; HIT_AIR_CHUNKS],
}

impl HitProgramAirLane {
    fn new() -> Self {
        Self {
            written: CachePadded::new(AtomicUsize::new(0)),
            drained: CachePadded::new(AtomicUsize::new(0)),
            chunks: core::array::from_fn(|_| PublishOnce::new()),
        }
    }

    #[inline]
    fn slot_coords(idx: usize) -> (usize, usize) {
        let shifted = (idx >> HIT_AIR_CHUNK_SHIFT) + 1;
        let chunk = usize::try_from(usize::BITS - 1 - shifted.leading_zeros()).unwrap_or(0);
        let base = ((1usize << chunk) - 1) << HIT_AIR_CHUNK_SHIFT;
        (chunk, idx - base)
    }

    fn push(&self, key: blaze_cas::Key, alloc: SharedAlloc<'static>) -> bool {
        // Allocate before reserving an index. A failed allocation must never
        // leave a hole that stops every later drain. PublishOnce::set can lose
        // while the winner is still WRITING, before get can see its value.
        let mut idx = self.written.load(Ordering::Relaxed);
        loop {
            let (chunk_idx, off) = Self::slot_coords(idx);
            let Some(cell) = self.chunks.get(chunk_idx) else { return false };
            let slots = match cell.get() {
                Some(slots) => slots,
                None => {
                    let cap = (1usize << HIT_AIR_CHUNK_SHIFT) << chunk_idx;
                    let mut chunk = Vec::with_capacity_in(cap, alloc);
                    for _ in 0..cap {
                        chunk.push(PublishOnce::new());
                    }
                    if let Err(unused) = cell.set(chunk) {
                        drop(unused);
                    }
                    let mut spin = bstd::sync::SpinWait::new();
                    loop {
                        if let Some(slots) = cell.get() {
                            break slots;
                        }
                        if !spin.spin() {
                            spin = bstd::sync::SpinWait::new();
                        }
                    }
                }
            };
            let Some(slot) = slots.get(off) else { return false };
            match self.written.compare_exchange(idx, idx + 1, Ordering::Relaxed, Ordering::Relaxed) {
                Ok(_) => {
                    return slot.set(key).is_ok();
                }
                Err(next) => idx = next,
            }
        }
    }

    fn drain(&self, out: &mut blaze_own::cap::Vec<blaze_cas::Key>) using alloc: Alloc<'_> {
        let end = self.written.load(Ordering::Acquire);
        let mut cur = self.drained.load(Ordering::Acquire);
        while cur < end {
            let (chunk_idx, off) = Self::slot_coords(cur);
            let Some(slots) = self.chunks.get(chunk_idx).and_then(PublishOnce::get) else {
                break;
            };
            let Some(&key) = slots.get(off).and_then(PublishOnce::get) else {
                // Producer reserved `cur` and has not published the key yet;
                // stop at this watermark so the next drain picks it up cleanly.
                break;
            };
            match self.drained.compare_exchange(cur, cur + 1, Ordering::AcqRel, Ordering::Acquire) {
                Ok(_) => {
                    out.push(key);
                    cur += 1;
                }
                Err(actual) => {
                    cur = actual;
                }
            }
        }
    }
}

struct HitProgramAirLog {
    lanes: Vec<HitProgramAirLane, SharedAlloc<'static>>,
    count: CachePadded<AtomicUsize>,
    alloc: SharedAlloc<'static>,
}

impl HitProgramAirLog {
    fn new_in(alloc: SharedAlloc<'static>) -> Self {
        let mut lanes = Vec::with_capacity_in(HIT_AIR_LANES, alloc);
        for _ in 0..HIT_AIR_LANES {
            lanes.push(HitProgramAirLane::new());
        }
        Self { lanes, count: CachePadded::new(AtomicUsize::new(0)), alloc }
    }

    fn record(&self, key: blaze_cas::Key) {
        if self.count.load(Ordering::Relaxed) >= MAX_DEP_AIR_ATTEMPTED {
            return;
        }
        let reserved = self
            .count
            .fetch_update(Ordering::AcqRel, Ordering::Acquire, |cur| {
                (cur < MAX_DEP_AIR_ATTEMPTED).then_some(cur + 1)
            })
            .is_ok();
        if !reserved {
            return;
        }
        let lane_idx = usize::from(key.0.0[0]) & (HIT_AIR_LANES - 1);
        if !self.lanes.get(lane_idx).is_some_and(|lane| lane.push(key, self.alloc)) {
            // This best-effort log is full or the slot was already published.
            // Release the unused global reservation for other lanes.
            self.count.fetch_sub(1, Ordering::Release);
        }
    }

    fn drain(&self, out: &mut blaze_own::cap::Vec<blaze_cas::Key>) using alloc: Alloc<'_> {
        for lane in self.lanes.iter() {
            lane.drain(out);
        }
    }
}

// ---------------------------------------------------------------------------
// Standard `RunCratesSource` shared by `build/walk` and `own_process`
// ---------------------------------------------------------------------------

/// Standard [`WorkerSource`] over post-check [`RunCrates`] + [`SyncTypedFrom`], using
/// [`TileTyping<SnapshotTyped>`] (with optional `reader_persisting` for dependency/toolchain
/// typed-record writeback), optional BZAIR01 writeback, and optional BLZLIR03
/// side-car capture.
pub(crate) struct RunCratesSource<'c, 'f, 't, 'b> {
    root: &'c Dir<ReadWrite>,
    crates: RunCrates<'f>,
    world: Option<SharedWorld<'f>>,
    index: std::sync::OnceLock<Result<IndexIn, WorkerInitError>>,
    sync_typed: SyncTypedFrom<'t>,
    dep_air_pool: Option<&'c DepBodyIrPool>,
    impl_shelf: Option<&'c dyn ShelfSource>,
    builder: &'b Builder,
    maker_entry: Option<ItemKey>,
    maker_start: MakerStart,
    make_watch: MakeWatch<'static>,
    lto_lir_mode: Option<(ExportLtoMachine, EmitMode)>,
    persist_typed: bool,
    epoch_budget: WorkerEpochBudget,
    heap: &'static Heap,
    hit_program_air: HitProgramAirLog,
}

impl<'c, 'f, 't, 'b> RunCratesSource<'c, 'f, 't, 'b> {
    #[expect(
        clippy::too_many_arguments,
        reason = "constructs canonical RunCratesSource over read-only post-check program handles"
    )]
    pub(crate) fn new(
        root: &'c Dir<ReadWrite>,
        crates: RunCrates<'f>,
        sync_typed: SyncTypedFrom<'t>,
        dep_air_pool: Option<&'c DepBodyIrPool>,
        impl_shelf: Option<&'c dyn ShelfSource>,
        builder: &'b Builder,
        maker_entry: Option<ItemKey>,
        maker_start: MakerStart,
        lto_lir_mode: Option<(ExportLtoMachine, EmitMode)>,
        persist_typed: bool,
        heap: &'static Heap,
    ) -> Self {
        let shared = heap.shared();
        Self {
            root,
            crates,
            world: None,
            index: std::sync::OnceLock::new(),
            sync_typed,
            dep_air_pool,
            impl_shelf,
            builder,
            maker_entry,
            maker_start,
            make_watch: MakeWatch::silent(),
            lto_lir_mode,
            persist_typed,
            epoch_budget: WorkerEpochBudget::EXPORT_DEFAULT,
            heap,
            hit_program_air: HitProgramAirLog::new_in(shared),
        }
    }

    #[inline]
    pub(crate) fn with_world_image(mut self, world: Option<WorldImage<'f>>) -> Self {
        self.world = world.map(|image| SharedWorld::new(image, self.heap.shared()));
        self
    }

    #[inline]
    pub(crate) fn with_make_watch(mut self, watch: MakeWatch<'static>) -> Self {
        self.make_watch = watch;
        self
    }

    #[inline]
    pub(crate) fn with_epoch_budget(mut self, budget: WorkerEpochBudget) -> Self {
        self.epoch_budget = budget;
        self
    }

    pub(crate) fn drain_hit_program_air(&self, out: &mut blaze_own::cap::Vec<blaze_cas::Key>) using alloc: Alloc<'_> {
        self.hit_program_air.drain(out);
    }

    fn record_hit_program_air(&self, key: blaze_cas::Key) {
        self.hit_program_air.record(key);
    }
}

impl<'c, 'f, 't, 'b> WorkerSource for RunCratesSource<'c, 'f, 't, 'b> {
    type Grant = Runnable;
    type Typing<'w> = TileTyping<'w, SnapshotTyped<'w>>
    where
        Self: 'w;
    type PendingBatch = WorkerTypedBatch;

    fn open_epoch<'w>(
        &'w self,
        _worker: usize,
        wcx: &'w Cx,
        frame: &'w Frame,
        shared_front: &SharedLazyFrontHandle,
        procs: Procs<'w>,
    ) -> Result<WorkerEpochParts<'w, Self::Typing<'w>>, WorkerInitError> {
        let shared = self.heap.shared();
        let seen: &'w TreesSeen = frame.alloc(TreesSeen::default());
        let names = names_in(wcx, self.root, self.crates, procs, seen, self.impl_shelf, frame)
            .map_err(|why| {
                WorkerInitError::of(shared_fmt(
                    format_args!("code_pool worker names_in failed: {why}"),
                    shared,
                ))
            })?;
        let reader = if self.persist_typed {
            self.sync_typed.reader_persisting(wcx, self.crates.snapshot(), self.heap.alloc(), shared)
        } else {
            self.sync_typed.reader(wcx, self.crates.snapshot(), self.heap.alloc())
        };
        // Prepare the same per-reader fact as Front2::from_records. This
        // also makes the lang crates' item columns resident before dispatch.
        names.records.name_lang_crates(names.lang_crates);
        if let Some(why) = names.records.first_failure() {
            return Err(WorkerInitError::of(shared_fmt(
                format_args!("code_pool worker language scope failed: {why}"), shared,
            )));
        }
        let index = self.index.get_or_init(|| {
            let result = IndexIn::from_source_in(names.records, names.lang_crates, shared);
            // each_lang logs unreadable records separately from duplicate lang items.
            // Never lend siblings a partial index after an unsuccessful read.
            if let Some(why) = names.records.first_failure() {
                return Err(WorkerInitError::of(shared_fmt(
                    format_args!("code_pool worker language records failed: {why}"), shared,
                )));
            }
            result.map_err(|why| WorkerInitError::of(shared_fmt(
                format_args!("code_pool worker language index failed: {why}"), shared,
            )))
        }).as_ref().map_err(|why| WorkerInitError::of(shared_fmt(format_args!("{why}"), shared)))?;
        let typing = TileTyping::new(reader, shared_front, self.heap.alloc()).with_index(index);
        Ok(WorkerEpochParts { names, typing })
    }

    #[inline]
    fn shared_world(&self) -> Option<&SharedWorld<'_>> {
        self.world.as_ref()
    }

    #[inline]
    fn builder(&self) -> &Builder {
        self.builder
    }

    #[inline]
    fn maker_entry(&self) -> Option<ItemKey> {
        self.maker_entry
    }

    #[inline]
    fn maker_start(&self) -> MakerStart {
        self.maker_start
    }

    #[inline]
    fn make_watch(&self) -> Option<MakeWatch<'static>> {
        Some(self.make_watch)
    }

    #[inline]
    fn lto_lir_mode(&self) -> Option<(ExportLtoMachine, EmitMode)> {
        self.lto_lir_mode
    }

    #[inline]
    fn epoch_budget(&self) -> WorkerEpochBudget {
        self.epoch_budget
    }

    fn take_pending<'w>(&self, typing: &Self::Typing<'w>) -> Option<Self::PendingBatch>
    where
        Self: 'w,
    {
        typing.kept.take_pending()
    }

    fn maybe_encode_dep_body_ir<'w>(
        &self,
        maker: &mut Maker<'w, PoolGrant<Self::Grant>, Self::Typing<'w>>,
        tabled: ItemKey,
        shared: SharedAlloc<'static>,
    ) -> Option<DepBodyIrRecord>
    where
        Self: 'w,
    {
        match self.dep_air_pool?.keep(self.sync_typed.ids, self.crates.snapshot(), tabled, || {
            maker.encode_air_in(tabled, shared)
        })? {
            DepBodyIrWriteback::Root(key) => {
                self.record_hit_program_air(key);
                None
            }
            DepBodyIrWriteback::Put(record) => Some(record),
        }
    }
}

// ---------------------------------------------------------------------------
// Worker Loop 1: Canonical Tier-0 Walk & JIT Worker (epoch-persistent)
// ---------------------------------------------------------------------------

/// The coordinator owns both channels. Returning from the worker therefore
/// disconnects neither, and JIT polling cannot distinguish Closed from Empty.
/// Track one accepted identity across epoch resets (including warm retries).
/// Only a successful handoff retires it. Never borrow an epoch's frame here.
struct WorkerInbox<'a, J, K, D> {
    jobs: &'a OwnedChan<J, SharedAlloc<'static>>,
    done: &'a OwnedChan<D, SharedAlloc<'static>>,
    wake: Option<&'a WakePipe>,
    identify: fn(&J) -> K,
    reject: &'a dyn Fn(K, &str) -> D,
    active: Option<K>,
    batch: tile_worker::Batch<J>,
    failure: Option<WorkerInitError>,
}

impl<'a, J, K, D> WorkerInbox<'a, J, K, D> {
    fn new(
        jobs: &'a OwnedChan<J, SharedAlloc<'static>>,
        done: &'a OwnedChan<D, SharedAlloc<'static>>,
        wake: Option<&'a WakePipe>,
        identify: fn(&J) -> K,
        reject: &'a dyn Fn(K, &str) -> D,
    ) -> Self {
        Self { jobs, done, wake, identify, reject, active: None, batch: tile_worker::Batch::new(), failure: None }
    }

    fn accept(&mut self, job: J) -> J {
        debug_assert!(self.active.is_none());
        self.active = Some((self.identify)(&job));
        job
    }

    fn open_frame(&mut self, cx: &Cx, heap: &'static Heap) -> Option<Frame> {
        match Frame::new(bstd::mem::Tag::Other) {
            Ok(frame) => Some(frame),
            Err(err) => {
                cx.event("code_pool: worker frame allocation failed");
                self.failure = Some(WorkerInitError::of(shared_fmt(
                    format_args!("cannot allocate frame for {}: {err}", self.jobs.name()), heap.shared(),
                )));
                None
            }
        }
    }

    fn recv(&mut self, cx: &Cx) -> Result<J, RecvError> {
        let job = self.jobs.recv(cx)?;
        Ok(self.accept(job))
    }

    fn try_recv(&mut self) -> Result<J, RecvError> {
        let job = self.jobs.try_recv()?;
        Ok(self.accept(job))
    }

    // Every live dispatch reserves a reply slot until the coordinator consumes
    // it (batch: workers * per_worker, JIT and suite: one per busy worker).
    // In particular join_and_drain joins BEFORE reading. Never wait on a Cx
    // or close the shared channel. Retain the exact reply across backpressure.
    fn publish(&self, mut reply: D) -> bool {
        let mut spin = bstd::sync::SpinWait::new();
        loop {
            match self.done.try_send(reply) {
                Ok(()) => {
                    if let Some(wake) = self.wake {
                        wake.notify();
                    }
                    return true;
                }
                Err(SendError::Closed(_)) => return false,
                Err(SendError::Full { value, .. } | SendError::Stopped { value, .. }) => {
                    reply = value;
                    if let Some(wake) = self.wake {
                        wake.notify();
                    }
                    if !spin.spin() {
                        spin = bstd::sync::SpinWait::new();
                    }
                }
            }
        }
    }

    fn complete(&mut self, cx: &Cx, reply: D) -> bool {
        let delivered = self.publish(reply);
        self.active = None;
        delivered && !cx.cancelled()
    }
}

impl<J, K, D> Drop for WorkerInbox<'_, J, K, D> {
    fn drop(&mut self) {
        // Closing serializes with dispatch. Even a producer that has only
        // claimed its slot must publish before try_recv can report Closed.
        self.jobs.close();
        let active = self.active.take();
        let why = self.failure.as_ref().map_or(
            "worker exited before completing its request",
            |err| err.message.as_str(),
        );
        let reject = |key| self.publish((self.reject)(key, why));
        let mut listening = active.map_or(true, reject);
        // A worker can exit with an active retry and a partially consumed
        // batch. Each buffered job still owns a reserved completion slot.
        for job in self.batch.as_slice().iter().rev() {
            if listening {
                listening = reject((self.identify)(job));
            }
        }
        while let Ok(job) = self.jobs.try_recv() {
            if listening {
                listening = reject((self.identify)(&job));
            }
        }
        if let Some(wake) = self.wake {
            wake.notify();
        }
    }
}

fn failed_walk<B>(
    worker: usize,
    row: usize,
    symbol: [u8; 32],
    message: String<SharedAlloc<'static>>,
) -> WorkerDone<B> {
    WorkerDone {
        worker,
        outcome: CompileOutcome {
            row,
            symbol,
            result: Err(CompileError::Fatal(message)),
            adopted_handoff: false,
            pending: None,
            lir_bytes: None,
            wave_calls: None,
            poly_artifact: None,
            content_key: None,
            built_lir_key: None,
            dep_body_ir: None,
            quotient_hits: 0,
            make_ns: 0,
            verify_ns: 0,
            sizes: None,
        },
    }
}

type WalkInbox<'a, G, B> = WorkerInbox<'a, CompileRequest<G>, (usize, [u8; 32]), WorkerDone<B>>;
type TierTicket = (Slot, [u8; 32], [u8; 32]);

fn cancelled_tier_up<'t>(worker: TierUpWorkerId, (slot, symbol, base_key): TierTicket) -> TierUpOutcome<'t> {
    TierUpOutcome {
        worker, slot, symbol, base_key, compiled: None, built_lir: None,
        inlined_callees: &[], cancelled: true,
    }
}

fn compile_cached_tier_up<'t>(
    worker: TierUpWorkerId,
    cx: &Cx,
    job: CachedLirWork<'t>,
    cache: Option<&BlzlirBodyCache>,
    machine: ExportLtoMachine,
    scratch: &mut L1TileArena,
    out: &blaze_mem::ArenaLocal<'t>,
    is_stopped: &dyn Fn() -> bool,
) -> TierUpOutcome<'t> {
    let CachedLirWork { slot, symbol, base_key, blzlir_bytes } = job;
    if let Some(cache) = cache {
        cache.insert(CodeSymbol(symbol), blzlir_bytes);
    }
    let opt = crate::work::unwinding(|| {
        compile_blzlir_to_opt_with_cache_in(
            CodeSymbol(symbol), blzlir_bytes, cache, machine, scratch, out, is_stopped,
        )
    });
    let (compiled, inlined_callees) = match opt {
        Ok(Some(c)) => (Some((c.record_id, c.code_bytes)), c.inlined_callees),
        Ok(None) if is_stopped() => return cancelled_tier_up(worker, (slot, symbol, base_key)),
        Ok(None) => {
            cx.event("code_pool: cached Tier-1 optimization declined");
            (None, &[][..])
        }
        Err(_) => {
            cx.event("code_pool: cached Tier-1 optimization panicked");
            scratch.reset();
            return cancelled_tier_up(worker, (slot, symbol, base_key));
        }
    };
    TierUpOutcome {
        worker, slot, symbol, base_key, compiled, built_lir: None, inlined_callees,
        cancelled: false,
    }
}

enum EpochEnd<J> {
    Done,
    Reset(Option<J>),
}

/// Measures a single worker phase, including when that phase unwinds.
#[must_use]
struct WalkPhaseTimer<'t, C: Fn() -> u64> {
    now_ns: C,
    started_ns: u64,
    elapsed_ns: &'t mut u64,
}

impl<'t, C: Fn() -> u64> WalkPhaseTimer<'t, C> {
    fn start(now_ns: C, elapsed_ns: &'t mut u64) -> Self {
        let started_ns = now_ns();
        Self { now_ns, started_ns, elapsed_ns }
    }
}

impl<C: Fn() -> u64> Drop for WalkPhaseTimer<'_, C> {
    fn drop(&mut self) {
        *self.elapsed_ns = (self.now_ns)().saturating_sub(self.started_ns);
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "single Tier-0 worker epoch over source, shared front, procs relay, inbox/done channels, slots, and frame"
)]
fn run_walk_worker_epoch<'w, S: WorkerSource>(
    worker: usize,
    relay_slot: usize,
    wcx: &'w Cx,
    clock: PoolClock<'w>,
    started_ns: u64,
    hand_wait: Duration,
    source: &'w S,
    shared_front: &SharedLazyFrontHandle,
    procs_side: ProcsSide<'w>,
    procs_relay: &'w WorkerProcsRelay,
    jobs: &mut WalkInbox<'_, S::Grant, S::PendingBatch>,
    tile: &mut L1TileArena,
    stop: Option<&AtomicBool>,
    active_slots: Option<&ActiveWorkerSlots>,
    worker_frame: &'w Frame,
    carry: &mut Option<CompileRequest<S::Grant>>,
    reset_at: &mut usize,
    collect_sizes: bool,
    enrich_refusals: bool,
    heap: &'static Heap,
) -> EpochEnd<CompileRequest<S::Grant>> {
    if stop.map_or(false, |flag| flag.load(Ordering::Acquire)) {
        return EpochEnd::Done;
    }
    let shared = heap.shared();
    let budget = source.epoch_budget();
    let worker_procs: &'w WorkerProcsClient<'w, 'w> =
        worker_frame.alloc(procs_relay.client(relay_slot, wcx, clock, PROCS_WAIT, worker_frame));
    let procs = procs_relay.procs_for(procs_side, worker_procs);
    let parts = match source.open_epoch(worker, wcx, worker_frame, shared_front, procs) {
        Ok(parts) => parts,
        Err(err) => {
            wcx.event("code_pool: walk worker failed to open epoch");
            jobs.failure = Some(err);
            return EpochEnd::Done;
        }
    };
    let lto_lir = source.lto_lir_mode().map(|(m, mode)| (m, mode, shared));
    let world = source.world_image();
    let tile_failure = |why: tile_worker::TileError| WorkerInitError::of(shared_fmt(format_args!("{why}"), shared));
    let mut maker = construct_maker_of_start::<S::Grant, S::Typing<'w>>(
        parts.names,
        source.maker_entry(),
        source.maker_start(),
        parts.typing,
        source.builder(),
        source.make_watch(),
        Some(SharedLazyFrontHandle::clone(shared_front)),
        lto_lir,
        source.export_override_crates(),
        heap.alloc(),
        None,
    );
    if let Some(world) = source.shared_world() {
        maker.attach_world(world.bridge());
    }
    // Only the tiered JIT driver installs a wake pipe.
    if jobs.wake.is_some() {
        maker.enable_wave_calls(shared);
    }

    let mut scratch = EntryBuffer::new(blaze_own::cap::Vec::new(), heap.alloc());
    let mut makes = 0usize;

    enum ExecOk {
        VerifiedHit { key: CodeKey, under: CodeKey },
        Made,
    }

    loop {
        if bstd::procs::CancelToken::active().is_cancelled()
            || stop.map_or(false, |flag| flag.load(Ordering::Acquire))
        {
            return EpochEnd::Done;
        }
        let job = match carry.take() {
            Some(j) => j,
            None => match jobs.next_tile_job(Some(wcx), world.as_ref(), parts.names) {
                Ok(j) => j,
                Err(tile_worker::TileError::Receive(_)) => return EpochEnd::Done,
                Err(why) => {
                    jobs.failure = Some(tile_failure(why));
                    return EpochEnd::Done;
                }
            },
        };
        if stop.map_or(false, |flag| flag.load(Ordering::Acquire)) {
            return EpochEnd::Done;
        }
        let last_tabled = job.order.tabled;
        scratch.clear();
        let was_warm = makes > 0;
        let t0_ns = clock.now_ns();
        if let Some(slots) = active_slots.filter(|slots| slots.is_enabled()) {
            let elapsed_ms = t0_ns.saturating_sub(started_ns) / 1_000_000;
            slots.begin(worker, job.row, elapsed_ms);
        }

        let mut verify_ns = 0;
        let mut make_ns = 0;
        let hits_before = maker.poly_stats().quotient_hits;
        let mut adopted_handoff = false;
        let mut lir_bytes: Option<Vec<u8, SharedAlloc<'static>>> = None;
        let made = {
            let _span = wcx.span("blaze code_pool: worker compiles one entry");
            jobs.prefetch_next(maker.world_bridge(), shared_front);
            crate::work::unwinding_msg(|| -> Result<ExecOk, WalkError<RunError>> {
                let mut prepared = false;
                if let WorkerVerify::Deferred(cand) = &job.verify {
                    if let Some(prog) = maker.program() {
                        prog.attach_shared(shared_front);
                    }
                    maker.prepare_local(job.enclosers.locals(), job.enclosers.enclosers());
                    if let Some(prog) = maker.program() {
                        prog.attach_shared(shared_front);
                    }
                    prepared = true;
                    let verified = {
                        let _timer = WalkPhaseTimer::start(|| clock.now_ns(), &mut verify_ns);
                        Make::verify(
                            &mut maker,
                            job.order.tabled,
                            job.name.as_slice(),
                            cand.entry_bytes.as_slice(),
                        )
                    };
                    let verdict = verified.map_err(|why| WalkError::Verify { tabled: job.order.tabled, why })?;
                    match verdict {
                        Some(Verdict::Holds) => {
                            return Ok(ExecOk::VerifiedHit { key: cand.key, under: cand.under });
                        }
                        Some(Verdict::Stale { .. } | Verdict::Needs { .. }) => {
                            // Stale cached entry: compile fresh on this worker immediately.
                        }
                        None => {
                            return Err(WalkError::Verify {
                                tabled: job.order.tabled,
                                why: RunError::OneBody {
                                    key: job.order.tabled,
                                    why: "code worker verifier returned no verdict (code_pool/worker.rs)",
                                },
                            });
                        }
                    }
                }
                if !prepared {
                    if let Some(prog) = maker.program() {
                        prog.attach_shared(shared_front);
                    }
                    maker.prepare_local(job.enclosers.locals(), job.enclosers.enclosers());
                    if let Some(prog) = maker.program() {
                        prog.attach_shared(shared_front);
                    }
                }
                let sealed = PoolGrant::wrap(job.proof);
                if let Some((root, flight_key, lir_only)) = &job.code_flight {
                    use blaze_cli_store_ops::code_store::{CodeHandoff, single_flight_code_entry};
                    use crate::single_flight::FlightRunError;
                    let make = core::cell::RefCell::new(&mut maker);
                    let handed_off = single_flight_code_entry(
                        root,
                        *flight_key,
                        *lir_only,
                        |entry| {
                            let _timer = WalkPhaseTimer::start(|| clock.now_ns(), &mut verify_ns);
                            Make::verify(&mut **make.borrow_mut(), job.order.tabled, job.name.as_slice(), entry)
                                .map(|verdict| matches!(verdict, Some(Verdict::Holds)))
                                .map_err(|why| WalkError::Verify { tabled: job.order.tabled, why })
                        },
                        || {
                            let mut maker = make.borrow_mut();
                            {
                                let _timer = WalkPhaseTimer::start(|| clock.now_ns(), &mut make_ns);
                                tile_worker::make(
                                    tile, job.order, &mut **maker, &sealed, job.name.as_slice(), &mut scratch,
                                )?;
                            }
                            lir_bytes = maker.take_captured_lir();
                            Ok(CodeHandoff::from_record(scratch.as_slice(), lir_bytes.as_deref(), *lir_only))
                        },
                    ).map_err(|error| match error {
                        FlightRunError::Compile(why) => why,
                        FlightRunError::Flight(_) => WalkError::Store(blaze_ladder::code_records::StoreError::Failed {
                            key: *flight_key,
                            what: "waiting for or publishing a CodeKey single-flight handoff",
                        }),
                    })?;
                    if let Some(handoff) = handed_off {
                        with alloc = scratch.get().1 {
                            scratch.extend_from_slice(&handoff.entry);
                        }
                        lir_bytes = handoff.lir.map(|lir| {
                            let mut bytes = Vec::with_capacity_in(lir.len(), shared);
                            bytes.extend_from_slice(&lir);
                            bytes
                        });
                        adopted_handoff = true;
                    }
                } else {
                    let _timer = WalkPhaseTimer::start(|| clock.now_ns(), &mut make_ns);
                    tile_worker::make(tile, job.order, &mut maker, &sealed, job.name.as_slice(), &mut scratch)?;
                }
                Ok(ExecOk::Made)
            }, shared)
        };
        tile.reset();

        if let Some(slots) = active_slots {
            slots.end(worker);
        }
        if let Some(prog) = maker.program() {
            prog.attach_shared(shared_front);
        }

        let mut sizes = None;
        let last_poly_artifact = maker.take_poly_artifact();
        let wave_calls = maker.take_wave_calls();
        let mut poly_artifact = None;
        let mut dep_body_ir: Option<DepBodyIrRecord> = None;
        let mut reset_after_reply = false;
        let result = match made {
            Ok(Ok(ExecOk::VerifiedHit { key, under })) => {
                makes = makes.saturating_add(1);
                if makes == 1 {
                    *reset_at = budget.first_make_reset_at(worker_frame.used());
                }
                Ok(CompileSuccess::VerifiedHit { key, under })
            }
            Ok(Ok(ExecOk::Made)) => {
                makes = makes.saturating_add(1);
                if makes == 1 {
                    *reset_at = budget.first_make_reset_at(worker_frame.used());
                }
                if collect_sizes {
                    sizes = maker.take_last_make();
                } else {
                    let _ = maker.take_last_make();
                }
                if !adopted_handoff && lir_bytes.is_none() {
                    lir_bytes = maker.take_captured_lir();
                }
                poly_artifact = last_poly_artifact;
                if !adopted_handoff && job.order.kind == RowKind::Instance {
                    match crate::work::unwinding(|| {
                        source.maybe_encode_dep_body_ir(&mut maker, job.order.tabled, shared)
                    }) {
                        Ok(record) => dep_body_ir = record,
                        Err(_) => {
                            wcx.event("code_pool: dependency IR encoding panicked");
                            reset_after_reply = true;
                        }
                    }
                }
                let mut out = Vec::with_capacity_in(scratch.len(), shared);
                out.extend_from_slice(scratch.as_slice());
                Ok(CompileSuccess::Made(out))
            }
            Ok(Err(why)) => {
                makes = makes.saturating_add(1);
                let _ = maker.take_last_make();
                if why.scope() == blaze_ladder::scope::Scope::One {
                    let mut refusal = cross_walk_error(why, shared);
                    if enrich_refusals && crate::work::unwinding(|| {
                        enrich_refusal_from_maker(
                            &maker,
                            job.order.tabled,
                            job.name.as_slice(),
                            &mut refusal,
                        );
                    }).is_err() {
                        wcx.event("code_pool: refusal enrichment panicked");
                        reset_after_reply = true;
                    }
                    Err(CompileError::Refused(refusal))
                } else {
                    Err(CompileError::Fatal(shared_fmt(format_args!("{why}"), shared)))
                }
            }
            Err(panic_msg) => {
                if was_warm {
                    return EpochEnd::Reset(Some(job));
                }
                Err(CompileError::Panicked(panic_msg))
            }
        };

        let pending = source.take_pending(maker.typing());
        let (content_key_val, built_lir_key) = match &result {
            Ok(CompileSuccess::Made(entry_bytes)) => {
                let ck = content_key(entry_bytes.as_slice());
                let blk = lir_bytes.as_ref()
                    .and(job.lir_key_spec.as_ref())
                    .filter(|spec| !spec.reads.is_empty())
                    .map(|spec| spec.as_ctx().key_for(ck));
                (Some(ck), blk)
            }
            Ok(CompileSuccess::VerifiedHit { .. }) | Err(_) => (None, None),
        };

        let was_panicked = matches!(&result, Err(CompileError::Panicked(_)));
        let by = wcx.until(clock.deadline_after(hand_wait));
        let sending = by.span("blaze code_pool: send compiled entry");
        if !jobs.complete(
            &sending,
            WorkerDone {
                worker,
                outcome: CompileOutcome {
                    row: job.row,
                    symbol: job.symbol,
                    result,
                    adopted_handoff,
                    pending,
                    lir_bytes,
                    wave_calls,
                    poly_artifact,
                    content_key: content_key_val,
                    built_lir_key,
                    dep_body_ir,
                    quotient_hits: maker.poly_stats().quotient_hits - hits_before,
                    make_ns,
                    verify_ns,
                    sizes,
                },
            },
        ) {
            return EpochEnd::Done;
        }
        // Reset the worker epoch after any caught panic so subsequent KeepGoing jobs never
        // observe half-mutated maker/frame state left behind by unwinding (Rule 3, Rule 20).
        if was_panicked || reset_after_reply {
            return EpochEnd::Reset(None);
        }

        let (live_bodies, store_tys) = maker.program().map_or((0, 0), |p| p.worker_epoch_load());
        match budget.check(worker_frame.used(), *reset_at, live_bodies, store_tys) {
            EpochReset::Continue => {}
            EpochReset::Hard => {
                return EpochEnd::Reset(None);
            }
            EpochReset::Soft => {
                let next = jobs.continues_cluster(last_tabled, world.as_ref(), parts.names);
                let next_job = match next {
                    Ok(true) => continue,
                    Ok(false) => jobs.next_tile_job(None, world.as_ref(), parts.names),
                    Err(why) => Err(why),
                };
                match next_job {
                    Ok(job) if job.order.tabled == last_tabled => *carry = Some(job),
                    Ok(job) => return EpochEnd::Reset(Some(job)),
                    Err(tile_worker::TileError::Receive(_)) => return EpochEnd::Reset(None),
                    Err(why) => {
                        jobs.failure = Some(tile_failure(why));
                        return EpochEnd::Done;
                    }
                }
            }
        }
    }
}

/// Top-level entry point for a Tier-0 walk or JIT worker thread across frame-reset epochs.
#[expect(
    clippy::too_many_arguments,
    reason = "outer epoch loop for a Tier-0 walk/JIT worker thread"
)]
pub(in crate::code_pool) fn run_walk_worker_loop<S: WorkerSource>(
    worker: usize,
    relay_slot: usize,
    wcx: &Cx,
    clock: PoolClock<'_>,
    started_ns: u64,
    hand_wait: Duration,
    source: &S,
    shared_front: &SharedLazyFrontHandle,
    procs_side: ProcsSide<'_>,
    procs_relay: &WorkerProcsRelay,
    jobs: &OwnedChan<CompileRequest<S::Grant>, SharedAlloc<'static>>,
    done: &OwnedChan<WorkerDone<S::PendingBatch>, SharedAlloc<'static>>,
    wake: Option<&WakePipe>,
    stop: Option<&AtomicBool>,
    active_slots: Option<&ActiveWorkerSlots>,
    collect_sizes: bool,
    enrich_refusals: bool,
    heap: &'static Heap,
) -> Result<(), core::convert::Infallible> {
    let reject = |(row, symbol), why: &str| {
        if let Some(slots) = active_slots {
            slots.end(worker);
        }
        // This path also runs during unwinding after allocation failure.
        let mut whole = true;
        let message = capped_words(
            &format_args!("code_pool worker {worker}: {why}"), heap.shared(), &mut whole,
        );
        if !whole {
            wcx.event("code_pool: truncated walk worker failure");
        }
        failed_walk(worker, row, symbol, message)
    };
    let mut jobs = WorkerInbox::new(jobs, done, wake, |job| (job.row, job.symbol), &reject);
    let Some(mut worker_frame) = jobs.open_frame(wcx, heap) else {
        return Ok(());
    };
    let budget = source.epoch_budget();
    let mut tile = L1TileArena::new();
    let mut carry: Option<CompileRequest<S::Grant>> = None;
    let mut reset_at = budget.frame_headroom;
    loop {
        if stop.map_or(false, |flag| flag.load(Ordering::Acquire)) {
            return Ok(());
        }
        worker_frame.reset();
        worker_frame.trim(budget.frame_keep);
        match run_walk_worker_epoch(
            worker,
            relay_slot,
            wcx,
            clock,
            started_ns,
            hand_wait,
            source,
            shared_front,
            procs_side,
            procs_relay,
            &mut jobs,
            &mut tile,
            stop,
            active_slots,
            &worker_frame,
            &mut carry,
            &mut reset_at,
            collect_sizes,
            enrich_refusals,
            heap,
        ) {
            EpochEnd::Done => return Ok(()),
            EpochEnd::Reset(next) => carry = next,
        }
    }
}

// ---------------------------------------------------------------------------
// Worker Loop 2: Persistent Per-Epoch Tier-1 opt Worker (fixes 58× rebuild!)
// ---------------------------------------------------------------------------

#[expect(
    clippy::too_many_arguments,
    reason = "single persistent Tier-1 opt worker epoch over reusable names_frame and tile"
)]
fn run_tier_up_epoch<'w, 't, S: WorkerSource>(
    worker: TierUpWorkerId,
    relay_slot: usize,
    wcx: &'w Cx,
    clock: PoolClock<'w>,
    source: &'w S,
    shared_front: &SharedLazyFrontHandle,
    procs_side: ProcsSide<'w>,
    procs_relay: &'w WorkerProcsRelay,
    inbox: &mut WorkerInbox<'_, TierUpWork<'t, S::Grant>, TierTicket, TierUpOutcome<'t>>,
    stop: Option<&AtomicBool>,
    out_local: &blaze_mem::ArenaLocal<'t>,
    blzlir_cache: Option<&BlzlirBodyCache>,
    machine: ExportLtoMachine,
    names_frame: &'w Frame,
    tile: &mut L1TileArena,
    carry: &mut Option<TierUpWork<'t, S::Grant>>,
    reset_at: &mut usize,
    heap: &'static Heap,
) -> EpochEnd<TierUpWork<'t, S::Grant>> {
    let is_stopped = || {
        wcx.cancelled()
            || bstd::procs::CancelToken::active().is_cancelled()
            || stop.map_or(false, |flag| flag.load(Ordering::Acquire))
    };
    let budget = source.epoch_budget();
    let tables = heap.alloc();
    // Lazily constructed on the FIRST `LowerAndOptimize` job of this epoch, then reused across
    // all subsequent hot functions until `WorkerEpochBudget` triggers a soft/hard reset (fixing
    // the 58× per-job `Maker` rebuild regression in `own_process.rs`).
    let mut maker_opt: Option<Maker<'w, PoolGrant<S::Grant>, S::Typing<'w>>> = None;
    let mut lowers = 0usize;
    let mut encoded_buf = Vec::new_in(tables);

    loop {
        if is_stopped() {
            return EpochEnd::Done;
        }
        let job = match carry.take() {
            Some(j) => j,
            None => match inbox.recv(wcx) {
                Ok(j) => j,
                Err(_) => return EpochEnd::Done,
            },
        };
        if is_stopped() {
            return EpochEnd::Done;
        }
        match job {
            TierUpWork::FromCachedLir { slot, symbol, base_key, blzlir_bytes } => {
                let mut reply = compile_cached_tier_up(
                    worker, wcx, CachedLirWork { slot, symbol, base_key, blzlir_bytes },
                    blzlir_cache, machine, tile, out_local, &is_stopped,
                );
                reply.cancelled |= reply.compiled.is_none() && is_stopped();
                if !inbox.complete(wcx, reply) {
                    return EpochEnd::Done;
                }
            }
            TierUpWork::LowerAndOptimize {
                slot,
                symbol,
                base_key,
                tabled,
                ref name,
                proof,
                ref enclosers,
                lir_cas_key,
            } => {
                let was_warm = lowers > 0;
                if maker_opt.is_none() {
                    if is_stopped() {
                        return EpochEnd::Done;
                    }
                    let worker_procs: &'w WorkerProcsClient<'w, 'w> = names_frame.alloc(
                        procs_relay.client(relay_slot, wcx, clock, PROCS_WAIT, names_frame),
                    );
                    let procs = procs_relay.procs_for(procs_side, worker_procs);
                    let Ok(index) = usize::try_from(worker.0) else {
                        inbox.failure = Some(WorkerInitError::of(shared_fmt(
                            format_args!("Tier-1 worker index {} exceeds usize", worker.0), heap.shared(),
                        )));
                        return EpochEnd::Done;
                    };
                    match source.open_epoch(
                        index,
                        wcx,
                        names_frame,
                        shared_front,
                        procs,
                    ) {
                        Ok(parts) => {
                            let mut maker = construct_maker_of_start::<S::Grant, S::Typing<'w>>(
                                parts.names,
                                source.maker_entry(),
                                source.maker_start(),
                                parts.typing,
                                source.builder(),
                                source.make_watch(),
                                Some(SharedLazyFrontHandle::clone(shared_front)),
                                None,
                                source.export_override_crates(),
                                tables,
                                None,
                            );
                            if let Some(world) = source.shared_world() {
                                maker.attach_world(world.bridge());
                            }
                            maker_opt = Some(maker);
                        }
                        Err(err) => {
                            // TierUpOutcome has no error payload. Cancellation
                            // releases the slot without persisting no-tierup.
                            wcx.event("code_pool: Tier-1 worker failed to open epoch");
                            inbox.failure = Some(err);
                            return EpochEnd::Done;
                        }
                    }
                }
                if is_stopped() {
                    return EpochEnd::Done;
                }

                let outcome = {
                    let Some(maker) = maker_opt.as_mut() else {
                        inbox.failure = Some(WorkerInitError::of(shared_fmt(
                            format_args!("Tier-1 worker epoch opened without a maker"), heap.shared(),
                        )));
                        return EpochEnd::Done;
                    };
                    let _span = wcx.span("blaze code_pool: Tier-1 opt lower and optimize");
                    crate::work::unwinding(|| {
                        if let Some(prog) = maker.program() {
                            prog.attach_shared(shared_front);
                        }
                        maker.prepare_local(enclosers.locals(), enclosers.enclosers());
                        if let Some(prog) = maker.program() {
                            prog.attach_shared(shared_front);
                        }
                        encoded_buf.clear();
                        let sealed = PoolGrant::wrap(proof);
                        if !capture_built_lir_in(
                            maker,
                            &sealed,
                            tabled,
                            name.as_slice(),
                            machine,
                            tile,
                            &mut encoded_buf,
                        ) {
                            wcx.event("code_pool: Tier-1 LIR capture declined");
                            return (None, None, &[][..], is_stopped());
                        }
                        let lir_bytes: &'t [u8] = out_local.alloc_slice_copy(encoded_buf.as_slice());
                        if let Some(cache) = blzlir_cache {
                            cache.insert(CodeSymbol(symbol), lir_bytes);
                        }
                        let built_lir = lir_cas_key.map(|k| (k, lir_bytes));
                        // If the child already exited while `capture_built_lir_in` was running,
                        // skip opt codegen immediately and still deliver `built_lir` (`BLZLIR03`)
                        // with `cancelled: true` so the next run promotes via fast `FromCachedLir`.
                        if is_stopped() {
                            return (None, built_lir, &[][..], true);
                        }
                        let (compiled, inlined_callees) = match compile_blzlir_to_opt_with_cache_in(
                            CodeSymbol(symbol),
                            lir_bytes,
                            blzlir_cache,
                            machine,
                            tile,
                            out_local,
                            &is_stopped,
                        ) {
                            Some(c) => (Some((c.record_id, c.code_bytes)), c.inlined_callees),
                            None if is_stopped() => return (None, built_lir, &[][..], true),
                            None => {
                                wcx.event("code_pool: Tier-1 optimization declined");
                                (None, &[][..])
                            }
                        };
                        (compiled, built_lir, inlined_callees, compiled.is_none() && is_stopped())
                    })
                };

                match outcome {
                    Ok((compiled, built_lir, inlined_callees, cancelled)) => {
                        lowers = lowers.saturating_add(1);
                        if lowers == 1 {
                            *reset_at = budget.first_make_reset_at(names_frame.used());
                        }
                        if !inbox.complete(
                            wcx,
                            TierUpOutcome {
                                worker,
                                slot,
                                symbol,
                                base_key,
                                compiled,
                                built_lir,
                                inlined_callees,
                                cancelled,
                            },
                        ) {
                            return EpochEnd::Done;
                        }
                        if cancelled || is_stopped() {
                            return EpochEnd::Done;
                        }
                        let (live_bodies, store_tys) = maker_opt
                            .as_ref()
                            .and_then(|m| m.program())
                            .map_or((0, 0), |p| p.worker_epoch_load());
                        match budget.check(names_frame.used(), *reset_at, live_bodies, store_tys) {
                            EpochReset::Continue => {}
                            EpochReset::Hard => return EpochEnd::Reset(None),
                            EpochReset::Soft => match inbox.try_recv() {
                                Ok(next) => {
                                    let same_fn = matches!(
                                        &next,
                                        TierUpWork::LowerAndOptimize { tabled: t, .. } if *t == tabled
                                    );
                                    if same_fn {
                                        *carry = Some(next);
                                    } else {
                                        return EpochEnd::Reset(Some(next));
                                    }
                                }
                                Err(_) => return EpochEnd::Reset(None),
                            },
                        }
                    }
                    Err(_) => {
                        wcx.event("code_pool: Tier-1 lowering or optimization panicked");
                        tile.reset();
                        if was_warm && !is_stopped() {
                            return EpochEnd::Reset(Some(job));
                        }
                        let reply = cancelled_tier_up(worker, (slot, symbol, base_key));
                        if !inbox.complete(wcx, reply) || is_stopped() {
                            return EpochEnd::Done;
                        }
                        return EpochEnd::Reset(None);
                    }
                }
            }
        }
    }
}

/// Top-level entry point for a persistent per-epoch Tier-1 opt worker thread.
#[expect(
    clippy::too_many_arguments,
    reason = "outer epoch loop for a persistent Tier-1 opt worker thread"
)]
pub(in crate::code_pool) fn run_tier_up_worker_loop<'t, S: WorkerSource>(
    worker: TierUpWorkerId,
    relay_slot: usize,
    wcx: &Cx,
    clock: PoolClock<'_>,
    source: &S,
    shared_front: &SharedLazyFrontHandle,
    procs_side: ProcsSide<'_>,
    procs_relay: &WorkerProcsRelay,
    inbox: &OwnedChan<TierUpWork<'t, S::Grant>, SharedAlloc<'static>>,
    done_ch: &OwnedChan<TierUpOutcome<'t>, SharedAlloc<'static>>,
    wake: Option<&WakePipe>,
    stop: Option<&AtomicBool>,
    tier_arena: &'t Arena,
    blzlir_cache: Option<&BlzlirBodyCache>,
    machine: ExportLtoMachine,
    heap: &'static Heap,
) -> Result<(), core::convert::Infallible> {
    let reject = |ticket, _: &str| cancelled_tier_up(worker, ticket);
    let mut inbox = WorkerInbox::new(inbox, done_ch, wake, |job| match job {
        TierUpWork::FromCachedLir { slot, symbol, base_key, .. }
        | TierUpWork::LowerAndOptimize { slot, symbol, base_key, .. } => (*slot, *symbol, *base_key),
    }, &reject);
    let out_local = tier_arena.local();
    let Ok(mut names_frame) = Frame::new(bstd::mem::Tag::Other) else {
        wcx.event("code_pool: Tier-1 names frame allocation failed");
        return Ok(());
    };
    let mut tile = L1TileArena::new();
    let budget = source.epoch_budget();
    let mut carry: Option<TierUpWork<'t, S::Grant>> = None;
    let mut reset_at = budget.frame_headroom;
    loop {
        if stop.map_or(false, |flag| flag.load(Ordering::Acquire)) {
            return Ok(());
        }
        names_frame.reset();
        names_frame.trim(budget.frame_keep);
        match run_tier_up_epoch(
            worker,
            relay_slot,
            wcx,
            clock,
            source,
            shared_front,
            procs_side,
            procs_relay,
            &mut inbox,
            stop,
            &out_local,
            blzlir_cache,
            machine,
            &names_frame,
            &mut tile,
            &mut carry,
            &mut reset_at,
            heap,
        ) {
            EpochEnd::Done => return Ok(()),
            EpochEnd::Reset(next) => carry = next,
        }
    }
}

/// Zero-frontend Tier-1 opt worker loop for `BLZLIR03` CAS hits (`CachedLirTierPool`).
///
/// Compiles cached `BLZLIR03` payloads to opt machine code without touching `WorkerSource`,
/// `SharedLazyFrontHandle`, `NamesRecords`, or `Maker`, keeping warm `Held::Today` runs 100% cold.
#[expect(
    clippy::too_many_arguments,
    reason = "zero-frontend Tier-1 opt worker loop over channel, wake pipe, stop flag, arena, and cache"
)]
pub(in crate::code_pool) fn run_cached_lir_worker_loop<'t>(
    worker: TierUpWorkerId,
    wcx: &Cx,
    inbox: &OwnedChan<CachedLirWork<'t>, SharedAlloc<'static>>,
    done_ch: &OwnedChan<TierUpOutcome<'t>, SharedAlloc<'static>>,
    wake: Option<&WakePipe>,
    stop: &AtomicBool,
    tier_arena: &'t Arena,
    blzlir_cache: Option<&BlzlirBodyCache>,
    machine: ExportLtoMachine,
) -> Result<(), core::convert::Infallible> {
    let reject = |ticket, _: &str| cancelled_tier_up(worker, ticket);
    let mut inbox = WorkerInbox::new(
        inbox, done_ch, wake, |job| (job.slot, job.symbol, job.base_key), &reject,
    );
    let is_stopped = || {
        wcx.cancelled()
            || bstd::procs::CancelToken::active().is_cancelled()
            || stop.load(Ordering::Acquire)
    };
    // A worker first scheduled by join must retire queued tickets through
    // WorkerInbox::drop without reserving scratch for a cancelled compile.
    if is_stopped() {
        return Ok(());
    }
    let out_local = tier_arena.local();
    let mut tile = L1TileArena::new();
    loop {
        if is_stopped() {
            return Ok(());
        }
        let job = match inbox.recv(wcx) {
            Ok(j) => j,
            Err(_) => return Ok(()),
        };
        if is_stopped() {
            return Ok(());
        }
        let mut reply = compile_cached_tier_up(
            worker, wcx, job, blzlir_cache, machine, &mut tile, &out_local, &is_stopped,
        );
        reply.cancelled |= reply.compiled.is_none() && is_stopped();
        if !inbox.complete(wcx, reply) {
            return Ok(());
        }
    }
}

// ---------------------------------------------------------------------------
// Worker Loop 3: Canonical Multi-Suite Worker (`test_drive` & `test_bins`)
// ---------------------------------------------------------------------------

/// Weakly-held per-suite [`SharedLazyFront`] shared across all workers compiling a given suite.
///
/// Freed automatically once every worker evicts or drops its makers for that suite (Rule 50).
pub(crate) struct SuiteFront {
    live: CachePadded<blaze_core::lock::Lock<Option<std::sync::Weak<SharedLazyFront, SharedAlloc<'static>>>>>,
    alloc: SharedAlloc<'static>,
    backing_heads: Option<BackingHeadsHandle>,
    backing_poly_code: Option<BackingPolyCodeHandle>,
}

impl SuiteFront {
    pub(crate) fn new(
        alloc: SharedAlloc<'static>,
        backing_heads: Option<BackingHeadsHandle>,
        backing_poly_code: Option<BackingPolyCodeHandle>,
    ) -> Self {
        Self {
            live: CachePadded::new(blaze_core::lock::Lock::new(
                "blaze code_pool: suite shared lazy front",
                None,
            )),
            alloc,
            backing_heads,
            backing_poly_code,
        }
    }

    /// Returns the live [`SharedLazyFrontHandle`] for this suite, or creates one.
    pub(crate) fn handle(&self) -> SharedLazyFrontHandle {
        if let Some(live) = self.live.lock().as_ref().and_then(std::sync::Weak::upgrade) {
            return live;
        }
        let made: SharedLazyFrontHandle = std::sync::Arc::new_in(
            SharedLazyFront::new_in(self.alloc)
                .with_backing_heads(self.backing_heads.clone())
                .with_backing_poly_code(self.backing_poly_code.clone()),
            self.alloc,
        );
        let mut live = self.live.lock();
        if let Some(raced) = live.as_ref().and_then(std::sync::Weak::upgrade) {
            return raced;
        }
        *live = Some(std::sync::Arc::downgrade(&made));
        made
    }
}

/// Read-only per-suite source descriptor shared across all workers of a multi-suite pool
/// (used identically by `test_drive` test suites and `test_bins` helper binaries).
#[derive(Clone, Copy)]
pub(crate) struct SuiteSource<'s> {
    pub crates: RunCrates<'s>,
    pub builder: Builder,
    pub make_watch: MakeWatch<'static>,
    pub front: &'s SuiteFront,
    pub impl_shelf: Option<&'s dyn ShelfSource>,
}

/// One compilation request sent to a multi-suite worker.
pub(crate) struct SuiteRequest {
    pub suite: SuiteId,
    pub order: Order,
    pub name: Vec<u8, SharedAlloc<'static>>,
    pub proof: Runnable,
    pub entry: Option<ItemKey>,
    pub start: MakerStart,
    pub enclosers: LocalEnclosers,
}

/// Completion sent back from a multi-suite worker to [`super::sched::MultiSuitePool`].
pub(in crate::code_pool) type SuiteDone =
    (Worker, Result<SuiteMade, CodeRefusal>);

pub(crate) struct SuiteMade {
    pub(crate) entry: Vec<u8, SharedAlloc<'static>>,
    pub(crate) poly_artifact: Option<PolyCanonicalArtifact>,
}

impl blaze_engine::code_pool::relay::KeptEntry for SuiteMade {
    type View = Self;

    fn held_bytes(&self) -> usize {
        let poly_bytes = match self.poly_artifact.as_ref() {
            Some(PolyCanonicalArtifact::Publish { bytes, .. } | PolyCanonicalArtifact::Retain { bytes, .. }) => bytes.len(),
            None => 0,
        };
        self.entry.len().saturating_add(poly_bytes)
    }

    fn view(&self) -> &Self {
        self
    }
}

type SuiteWorkerMaker<'w> =
    Maker<'w, PoolGrant<Runnable>, TileTyping<'w, SnapshotTyped<'w>>>;

const SUITE_NO_SUITE: &str =
    "the make names a suite this code_pool does not have (code_pool/worker.rs)";
const SUITE_NO_NAMES: &str =
    "its suite's names records could not be made on the code worker (code_pool/worker.rs)";
const SUITE_ANOTHER_START: &str =
    "the make was handed a maker made for another entry or start (code_pool/worker.rs)";
const SUITE_PANICKED: &str =
    "the make of this instance panicked on its code worker; the worker forgot this suite's makers (code_pool/worker.rs)";

fn suite_refused(tabled: ItemKey, why: &'static str) -> WalkError<RunError> {
    WalkError::Make { tabled, why: RunError::OneBody { key: tabled, why } }
}

/// LRU-bounded `(SuiteId, MakerKind)` resident maker cache on one multi-suite worker.
///
/// All `MakerStart::Direct(_)` tests in the same suite share ONE resident maker retargeted via
/// `set_direct_entry`.
pub(in crate::code_pool) struct SuiteMakersCache<M> {
    kept: crate::guarded::Guarded<'static, blaze_own::cap::Vec<(SuiteId, MakerKind, M)>>,
    cap: usize,
    evicted: bool,
}

impl<M> SuiteMakersCache<M> {
    pub(in crate::code_pool) fn new(alloc: Alloc<'static>, cap: usize) -> Self {
        Self { kept: crate::guarded::guard(blaze_own::cap::Vec::new(), alloc), cap: cap.max(1), evicted: false }
    }

    #[inline]
    pub(in crate::code_pool) fn evicted(&self) -> bool {
        self.evicted
    }

    #[inline]
    pub(in crate::code_pool) fn len(&self) -> usize {
        self.kept.0.len()
    }

    pub(in crate::code_pool) fn get_or_insert_with(
        &mut self,
        suite: SuiteId,
        entry: Option<ItemKey>,
        start: MakerStart,
        tabled: ItemKey,
        make: impl FnOnce() -> Result<M, WalkError<RunError>>,
        made_for: impl Fn(&M) -> MakerKind,
        retarget_direct: impl Fn(&mut M, Option<ItemKey>, MakerStart) -> bool,
    ) -> Result<&mut M, WalkError<RunError>> {
        let kind = MakerKind::of(entry, start);
        let found = self.kept.0
            .iter()
            .position(|(kept_suite, kept_kind, _)| *kept_suite == suite && *kept_kind == kind);
        let at = match found {
            Some(at) => {
                if let Some(tail) = self.kept.0.get_mut(at..) {
                    tail.rotate_left(1);
                }
                self.kept.0.len() - 1
            }
            None => {
                let maker = make()?;
                if self.kept.0.len() >= self.cap {
                    drop(self.kept.0.remove_shift(0));
                    self.evicted = true;
                }
                with alloc = self.kept.1 {
                    self.kept.0.push((suite, kind, maker));
                }
                self.kept.0.len() - 1
            }
        };
        let Some((_, _, maker)) = self.kept.0.get_mut(at) else {
            return Err(suite_refused(tabled, SUITE_ANOTHER_START));
        };
        if made_for(maker) != kind {
            return Err(suite_refused(tabled, SUITE_ANOTHER_START));
        }
        if matches!(start, MakerStart::Direct(_)) && !retarget_direct(maker, entry, start) {
            return Err(suite_refused(tabled, SUITE_ANOTHER_START));
        }
        Ok(maker)
    }

    pub(in crate::code_pool) fn kept(
        &self,
        suite: SuiteId,
        entry: Option<ItemKey>,
        start: MakerStart,
    ) -> Option<&M> {
        let kind = MakerKind::of(entry, start);
        self.kept.0
            .iter()
            .find(|(kept_suite, kept_kind, _)| *kept_suite == suite && *kept_kind == kind)
            .map(|(_, _, maker)| maker)
    }

    pub(in crate::code_pool) fn forget(&mut self, suite: SuiteId) {
        self.kept.0.retain_mut(|(kept_suite, _, _)| *kept_suite != suite);
    }
}

const SUITE_FRAME_LEVELS: [(usize, &str); 8] = [
    (64 << 20, "blaze code_pool: suite worker frame reached 64 MiB"),
    (128 << 20, "blaze code_pool: suite worker frame reached 128 MiB"),
    (256 << 20, "blaze code_pool: suite worker frame reached 256 MiB"),
    (512 << 20, "blaze code_pool: suite worker frame reached 512 MiB"),
    (1 << 30, "blaze code_pool: suite worker frame reached 1 GiB"),
    (2 << 30, "blaze code_pool: suite worker frame reached 2 GiB"),
    (3 << 30, "blaze code_pool: suite worker frame reached 3 GiB"),
    (4 << 30, "blaze code_pool: suite worker frame reached 4 GiB"),
];

fn say_suite_frame_levels(cx: &Cx, frame: &Frame, reached: &Cell<usize>) {
    let committed = frame.committed();
    let mut at = reached.get();
    while let Some(&(bytes, name)) = SUITE_FRAME_LEVELS.get(at) {
        if committed < bytes {
            break;
        }
        let _span = cx.span(name);
        at += 1;
    }
    reached.set(at);
}

#[expect(
    clippy::too_many_arguments,
    reason = "single multi-suite worker epoch over shared suites, procs relay, inbox/done channels, and reusable frame"
)]
fn run_suite_worker_epoch<'w, 't: 'w>(
    worker: Worker,
    wcx: &'w Cx,
    clock: PoolClock<'w>,
    hand_wait: Duration,
    root: &'w Dir<ReadWrite>,
    suites: &'w [Option<SuiteSource<'w>>],
    typed: SyncTypedFrom<'t>,
    procs_side: ProcsSide<'w>,
    procs_relay: &'w WorkerProcsRelay,
    inbox: &mut WorkerInbox<'_, SuiteRequest, (), SuiteDone>,
    worker_frame: &'w Frame,
    reached: &Cell<usize>,
    tile: &mut L1TileArena,
    carry: &mut Option<SuiteRequest>,
    heap: &'static Heap,
) -> EpochEnd<SuiteRequest> {
    let shared = heap.shared();
    let tables = heap.alloc();
    let worker_procs: &'w WorkerProcsClient<'w, 'w> =
        worker_frame.alloc(procs_relay.client(worker.0, wcx, clock, PROCS_WAIT, worker_frame));
    let procs = procs_relay.procs_for(procs_side, worker_procs);

    let mut names_by_suite = with alloc = tables {
        let mut names = crate::guarded::Scratch::with_capacity(suites.len());
        names.resize(suites.len(), None);
        names
    };
    let mut makers: SuiteMakersCache<SuiteWorkerMaker<'w>> =
        SuiteMakersCache::new(tables, SUITE_WORKER_MOST_MAKERS);
    let mut scratch = EntryBuffer::new(blaze_own::cap::Vec::new(), tables);
    let mut makes = 0usize;
    let mut reset_needed = false;
    let mut reset_at = SUITE_FRAME_RESET_AT;

    loop {
        if bstd::procs::CancelToken::active().is_cancelled() {
            return EpochEnd::Done;
        }
        let (job, allow_retry) = match carry.take() {
            Some(j) => (j, false),
            None => match inbox.recv(wcx) {
                Ok(j) => (j, true),
                Err(_) => return EpochEnd::Done,
            },
        };
        scratch.clear();
        let was_warm = allow_retry && makes > 0;
        let outcome = {
            let _span = wcx.span("blaze code_pool: suite worker compiles one entry");
            crate::work::unwinding(|| -> Result<Option<PolyCanonicalArtifact>, WalkError<RunError>> {
                let at = usize::try_from(job.suite.0)
                    .map_err(|_| suite_refused(job.order.tabled, SUITE_NO_SUITE))?;
                let side: &'w SuiteSource<'w> = suites
                    .get(at)
                    .and_then(|s| s.as_ref())
                    .ok_or_else(|| suite_refused(job.order.tabled, SUITE_NO_SUITE))?;
                let names = match names_by_suite.get(at).copied().flatten() {
                    Some(n) => n,
                    None => {
                        let seen: &'w TreesSeen = worker_frame.alloc(TreesSeen::default());
                        let opened = names_in(
                            wcx,
                            root,
                            side.crates,
                            procs,
                            seen,
                            side.impl_shelf,
                            worker_frame,
                        )
                        .map_err(|_| suite_refused(job.order.tabled, SUITE_NO_NAMES))?;
                        if let Some(slot) = names_by_suite.get_mut(at) {
                            *slot = Some(opened);
                        }
                        opened
                    }
                };
                let before_makers = makers.len();
                let maker = makers.get_or_insert_with(
                    job.suite,
                    job.entry,
                    job.start,
                    job.order.tabled,
                    || {
                        let shared_front = side.front.handle();
                        let reader = typed.reader(wcx, side.crates.snapshot(), tables);
                        let typing = TileTyping::new(reader, &shared_front, tables);
                        Ok(construct_maker_of_start::<Runnable, _>(
                            names,
                            job.entry,
                            job.start,
                            typing,
                            &side.builder,
                            Some(side.make_watch),
                            Some(shared_front),
                            None,
                            None,
                            tables,
                            None,
                        ))
                    },
                    Maker::made_for,
                    Maker::set_direct_entry,
                )?;
                maker.prepare_local(job.enclosers.locals(), job.enclosers.enclosers());
                let sealed = PoolGrant::wrap(job.proof);
                let res = tile_worker::make(tile, job.order, maker, &sealed, job.name.as_slice(), &mut scratch)
                    .map(|()| maker.take_poly_artifact());
                say_suite_frame_levels(wcx, worker_frame, reached);
                let cold_resident = makers.len() > before_makers && !makers.evicted();
                if cold_resident {
                    let used = worker_frame.used();
                    if used >= reset_at && used < SUITE_FRAME_HARD_RESET_AT {
                        reset_at = used.saturating_add(256 << 20).min(SUITE_FRAME_HARD_RESET_AT);
                    }
                }
                res
            })
        };

        tile.reset();
        let reply = match outcome {
            Ok(Ok(poly_artifact)) => {
                makes = makes.saturating_add(1);
                let mut entry = Vec::with_capacity_in(scratch.len(), shared);
                entry.extend_from_slice(scratch.as_slice());
                Ok(SuiteMade { entry, poly_artifact })
            }
            Ok(Err(why)) => {
                makes = makes.saturating_add(1);
                let mut refusal = cross_walk_error(why, shared);
                let enrich_panicked = makers
                    .kept(job.suite, job.entry, job.start)
                    .map_or(false, |maker| {
                        crate::work::unwinding(|| {
                            enrich_refusal_from_maker(
                                maker,
                                job.order.tabled,
                                job.name.as_slice(),
                                &mut refusal,
                            );
                        })
                        .is_err()
                    });
                if enrich_panicked {
                    makers.forget(job.suite);
                    if let Some(slot) = usize::try_from(job.suite.0).ok().and_then(|at| names_by_suite.get_mut(at)) {
                        *slot = None;
                    }
                    reset_needed = true;
                }
                Err(refusal)
            }
            Err(_panicked) => {
                makers.forget(job.suite);
                if let Some(slot) = usize::try_from(job.suite.0).ok().and_then(|at| names_by_suite.get_mut(at)) {
                    *slot = None;
                }
                reset_needed = true;
                if was_warm {
                    return EpochEnd::Reset(Some(job));
                }
                Err(cross_walk_error(suite_refused(job.order.tabled, SUITE_PANICKED), shared))
            }
        };

        let by = wcx.until(clock.deadline_after(hand_wait));
        let sending = by.span("blaze code_pool: suite worker hands back entry");
        if !inbox.complete(&sending, (worker, reply)) {
            return EpochEnd::Done;
        }

        let used = worker_frame.used();
        if reset_needed
            || used >= reset_at
            || (makers.evicted() && used >= SUITE_FRAME_EVICT_RESET_AT)
        {
            return EpochEnd::Reset(None);
        }
    }
}

/// Top-level entry point for a multi-suite test / helper-binary worker thread.
#[expect(
    clippy::too_many_arguments,
    reason = "outer epoch loop for a multi-suite worker thread"
)]
pub(in crate::code_pool) fn run_suite_worker_loop<'s, 't>(
    worker: Worker,
    wcx: &Cx,
    clock: PoolClock<'_>,
    hand_wait: Duration,
    root: &'s Dir<ReadWrite>,
    suites: &'s [Option<SuiteSource<'s>>],
    typed: SyncTypedFrom<'t>,
    procs_side: ProcsSide<'s>,
    procs_relay: &WorkerProcsRelay,
    inbox: &OwnedChan<SuiteRequest, SharedAlloc<'static>>,
    done: &OwnedChan<SuiteDone, SharedAlloc<'static>>,
    heap: &'static Heap,
) -> Result<(), core::convert::Infallible> {
    // The relay associates the one outstanding request with its worker.
    // An infrastructure failure must not be attributed to a body.
    let reject = |(), why: &str| {
        let refusal = super::panicked_refusal(
            None, format_args!("code_pool suite worker {}: {why}", worker.0), heap.shared(),
        );
        (worker, Err(refusal))
    };
    let mut inbox = WorkerInbox::new(inbox, done, None, |_| (), &reject);
    let Some(mut worker_frame) = inbox.open_frame(wcx, heap) else {
        return Ok(());
    };
    let reached = Cell::new(0usize);
    let mut tile = L1TileArena::new();
    let mut carry: Option<SuiteRequest> = None;
    loop {
        worker_frame.reset();
        worker_frame.trim(SUITE_FRAME_KEEP);
        match run_suite_worker_epoch(
            worker,
            wcx,
            clock,
            hand_wait,
            root,
            suites,
            typed,
            procs_side,
            procs_relay,
            &mut inbox,
            &worker_frame,
            &reached,
            &mut tile,
            &mut carry,
            heap,
        ) {
            EpochEnd::Done => return Ok(()),
            EpochEnd::Reset(next) => carry = next,
        }
    }
}

#[cfg(test)]
mod tests {
    use blaze_ladder::code_records::{CodeRecordError, StoreError};
    use blaze_ladder::run::Named;
    use blaze_own::testing::heap;

    use super::super::body_cache::{SCRATCH_TRIM_ABOVE, SCRATCH_TRIM_KEEP, LIR_SCRATCH_FRAME_RESERVE, reset_and_trim_scratch};
    use super::{
        CodeKey, CompileError, Frame, HitProgramAirLane, HitProgramAirLog, ItemKey, MakerKind,
        MakerStart, Ordering, PublishOnce, RecvError, RunError, SendError, Slot, String, SuiteId,
        SuiteMakersCache, TierUpWorkerId, WakePipe, WalkError, WorkerInbox, WorkerInitError,
        cancelled_tier_up, cross_walk_error, failed_walk, shared_fmt,
    };

    #[test]
    fn worker_exit_retires_each_accepted_row_and_disconnects_only_its_inbox() {
        use core::num::NonZeroUsize;
        use bstd::sync::chan::owned;

        let shared = heap().shared();
        let capacity = NonZeroUsize::new(2).expect("two in-flight rows");
        // Failure before dispatch, during cold init, or with a carried
        // request. Only nonblocking operations: no sleep or timeout oracle.
        for accepted in 0..=2usize {
            for unwind in [false, true] {
                let jobs = owned("worker exit test inbox", capacity, shared);
                let done = owned("worker exit test done", capacity, shared);
                #[cfg(unix)]
                let wake = Some(WakePipe::new().expect("worker wake pipe"));
                #[cfg(not(unix))]
                let wake: Option<WakePipe> = None;
                for row in 0..accepted {
                    jobs.try_send(row).expect("dispatch");
                }
                let result = crate::work::unwinding(|| {
                    let reject = |row, why: &str| {
                        let mut message = String::new_in(shared);
                        message.try_push_str(why).expect("worker diagnostic");
                        failed_walk::<()>(3, row, [7; 32], message)
                    };
                    let mut inbox = WorkerInbox::new(&jobs, &done, wake.as_ref(), |row| *row, &reject);
                    if accepted == 2 {
                        assert_eq!(inbox.try_recv(), Ok(0));
                        inbox.batch.push(jobs.try_recv().expect("buffer second job")).expect("room");
                    }
                    if unwind {
                        panic!("injected worker unwind");
                    }
                    inbox.failure = Some(WorkerInitError::of(shared_fmt(
                        format_args!("injected epoch failure"), shared,
                    )));
                });
                assert_eq!(result.is_err(), unwind);
                if let Some(wake) = wake {
                    assert!(wake.clear_if_armed());
                    assert!(!wake.clear_if_armed());
                }
                assert!(matches!(jobs.try_send(9), Err(SendError::Closed(_))));
                assert!(matches!(jobs.try_recv(), Err(RecvError::Closed { .. })));
                for row in 0..accepted {
                    let reply = done.try_recv().expect("terminal outcome already visible");
                    assert_eq!(reply.worker, 3);
                    assert_eq!(reply.outcome.row, row);
                    assert_eq!(reply.outcome.symbol, [7; 32]);
                    let Err(CompileError::Fatal(message)) = reply.outcome.result else {
                        panic!("expected a fatal worker failure");
                    };
                    if !unwind {
                        assert!(message.as_str().contains("injected epoch failure"));
                    }
                }
                assert!(matches!(done.try_recv(), Err(RecvError::Empty { .. })));
            }
        }
    }

    #[test]
    fn cancelled_worker_preserves_completed_reply_and_retires_only_pending_tickets() {
        use core::num::{NonZeroU32, NonZeroUsize};
        use bstd::sync::chan::owned;

        let io: bstd::io::Io = bstd::test::native("/tmp".as_ref()).expect("test world");
        io.with_test_workers(NonZeroU32::MIN, |cx| {
            let cancel = bstd::cx::CancelSource::new();
            let child = cx.with_cancel_token(&cancel.token());
            let shared = heap().shared();
            let cap = NonZeroUsize::new(2).expect("two tickets");
            let jobs = owned("Tier-1 tickets", cap, shared);
            let done = owned("Tier-1 replies", cap, shared);
            let first = (Slot(2), [3; 32], [4; 32]);
            let second = (Slot(5), [6; 32], [7; 32]);
            jobs.try_send(first).expect("first ticket");
            jobs.try_send(second).expect("second ticket");
            let worker = TierUpWorkerId(1);
            let reject = |ticket, _: &str| cancelled_tier_up(worker, ticket);
            let mut inbox = WorkerInbox::new(&jobs, &done, None, |ticket| *ticket, &reject);
            assert_eq!(inbox.try_recv(), Ok(first));
            let mut reply = cancelled_tier_up(worker, first);
            reply.built_lir = Some(([8; 32], b"captured"));
            cancel.cancel();
            jobs.close();
            assert!(!inbox.complete(&child, reply));
            drop(inbox);
            let captured = done.try_recv().expect("completed reply");
            assert_eq!(captured.built_lir, reply.built_lir);
            let pending = done.try_recv().expect("pending cancellation");
            assert_eq!((pending.slot, pending.symbol, pending.base_key), second);
            assert!(pending.cancelled && pending.compiled.is_none() && pending.built_lir.is_none());
            assert!(matches!(done.try_recv(), Err(RecvError::Empty { .. })));

            // Normal teardown with both channels closed has no outstanding work.
            done.close();
            drop(WorkerInbox::new(&jobs, &done, None, |ticket| *ticket, &reject));
            assert!(matches!(done.try_recv(), Err(RecvError::Closed { .. })));
        });
    }

    #[derive(Debug)]
    struct FakeMaker {
        entry: Option<ItemKey>,
        start: MakerStart,
        retargets: usize,
    }

    impl FakeMaker {
        fn kind(&self) -> MakerKind {
            MakerKind::of(self.entry, self.start)
        }

        fn retarget(&mut self, entry: Option<ItemKey>, start: MakerStart) -> bool {
            if matches!((self.start, start), (MakerStart::Direct(_), MakerStart::Direct(_))) {
                self.entry = entry;
                self.start = start;
                self.retargets += 1;
                true
            } else {
                false
            }
        }
    }

    #[test]
    fn suite_makers_cache_shares_direct_entry_and_evicts_lru() {
        let alloc = heap().alloc();
        let mut cache = SuiteMakersCache::<FakeMaker>::new(alloc, 2);
        let direct_a = MakerStart::Direct(blaze_id::ItemKey(blaze_ids::ContentId([1; 32])));
        let direct_b = MakerStart::Direct(blaze_id::ItemKey(blaze_ids::ContentId([2; 32])));

        let mut created = 0usize;
        let m1 = cache
            .get_or_insert_with(
                SuiteId(0),
                Some(ItemKey(10)),
                direct_a,
                ItemKey(10),
                || {
                    created += 1;
                    Ok(FakeMaker { entry: Some(ItemKey(10)), start: direct_a, retargets: 0 })
                },
                FakeMaker::kind,
                FakeMaker::retarget,
            )
            .expect("first direct maker");
        assert_eq!(m1.retargets, 1);
        assert_eq!(created, 1);

        // Second direct test in the SAME suite reuses and retargets the single resident maker.
        let m2 = cache
            .get_or_insert_with(
                SuiteId(0),
                Some(ItemKey(11)),
                direct_b,
                ItemKey(11),
                || {
                    created += 1;
                    Ok(FakeMaker { entry: Some(ItemKey(11)), start: direct_b, retargets: 0 })
                },
                FakeMaker::kind,
                FakeMaker::retarget,
            )
            .expect("retargeted direct maker");
        assert_eq!(created, 1, "same-suite Direct tests must share one maker");
        assert_eq!(m2.entry, Some(ItemKey(11)));
        assert_eq!(m2.retargets, 2);
        assert!(!cache.evicted());

        // Inserting suite 1 fills cap 2; inserting suite 2 evicts LRU suite 0.
        for s in [SuiteId(1), SuiteId(2)] {
            let _ = cache
                .get_or_insert_with(
                    s,
                    None,
                    MakerStart::ByRule,
                    ItemKey(20),
                    || {
                        created += 1;
                        Ok(FakeMaker { entry: None, start: MakerStart::ByRule, retargets: 0 })
                    },
                    FakeMaker::kind,
                    FakeMaker::retarget,
                )
                .expect("suite maker");
        }
        assert!(cache.evicted());
        assert_eq!(cache.len(), 2);
        assert!(cache.kept(SuiteId(0), Some(ItemKey(11)), direct_b).is_none());
        assert!(cache.kept(SuiteId(1), None, MakerStart::ByRule).is_some());
        assert!(cache.kept(SuiteId(2), None, MakerStart::ByRule).is_some());
    }

    #[test]
    fn cross_walk_error_preserves_one_vs_suite_scope() {
        let shared = heap().shared();
        let item = ItemKey(7);

        let one_err = WalkError::Make {
            tabled: item,
            why: RunError::OneBody { key: item, why: "body refusal" },
        };
        let crossed_one = cross_walk_error(one_err, shared);
        assert_eq!(crossed_one.scope(), blaze_ladder::scope::Scope::One);
        assert_eq!(crossed_one.at, Some((item, 0)));

        let named = Named {
            path: "lib::f".into(),
            at: blaze_ladder::front_words::At { file: 0, place: 0 },
        };
        let store_err = WalkError::Make {
            tabled: item,
            why: RunError::CodeRecord {
                function: named,
                error: CodeRecordError::Store(StoreError::TwoValues {
                    key: CodeKey(blaze_ids::ContentId([9; 32])),
                }),
            },
        };
        let crossed_suite = cross_walk_error(store_err, shared);
        assert_eq!(crossed_suite.scope(), blaze_ladder::scope::Scope::Suite);
        assert_eq!(crossed_suite.at, None);
    }

    #[test]
    fn walk_phase_timer_separates_verify_and_make_even_on_unwind() {
        let tick = core::cell::Cell::new(100);
        let mut verify_ns = 0;
        let mut make_ns = 0;
        {
            let _timer = super::WalkPhaseTimer::start(|| tick.get(), &mut verify_ns);
            tick.set(110);
        }
        assert_eq!((verify_ns, make_ns), (10, 0), "a verified hit never enters make");

        tick.set(125);
        let failed = crate::work::unwinding(|| {
            let _timer = super::WalkPhaseTimer::start(|| tick.get(), &mut make_ns);
            tick.set(225);
            panic!("make unwinds");
        });
        assert!(failed.is_err());
        assert_eq!((verify_ns, make_ns), (10, 100), "make and inter-phase work never reach the verify timer");
    }

    #[test]
    fn worker_scratch_reserves_exceed_trim_and_handle_large_bump_alloc() {
        assert!(LIR_SCRATCH_FRAME_RESERVE >= (512 << 20));
        assert!(LIR_SCRATCH_FRAME_RESERVE > SCRATCH_TRIM_ABOVE);

        let mut frame = Frame::with_reserve(LIR_SCRATCH_FRAME_RESERVE, bstd::mem::Tag::Other)
            .expect("2 GiB virtual reserve");
        {
            let erased = blaze_own::Erased::new(&frame);
            // Single-job allocation >20 MiB (and > SCRATCH_TRIM_ABOVE = 32 MiB) of u32s.
            let count = (40 << 20) / core::mem::size_of::<u32>();
            with alloc = erased.handle() {
                let mut words = crate::guarded::Scratch::with_capacity(count);
                words.resize(count, 0xA5A5_5A5A_u32);
                assert_eq!(words[count - 1], 0xA5A5_5A5A);
            }
            assert!(frame.used() >= (40 << 20));
            assert!(frame.committed() > SCRATCH_TRIM_ABOVE);
        }
        assert!(frame.committed() > SCRATCH_TRIM_ABOVE);

        reset_and_trim_scratch(&mut frame);
        assert_eq!(frame.used(), 0);
        assert!(
            frame.committed() <= SCRATCH_TRIM_KEEP,
            "expected committed {} <= {} after reset_and_trim_scratch",
            frame.committed(),
            SCRATCH_TRIM_KEEP
        );
    }

    #[test]
    fn air_drain_stops_at_an_unpublished_ticket_then_resumes_in_order() {
        let lane = HitProgramAirLane::new();
        let heap = heap();
        let key = |byte| blaze_cas::Key(blaze_ids::ContentId([byte; 32]));
        lane.push(key(1), heap.shared());
        // Pause writer two between reserving its index and publishing its key.
        assert_eq!(lane.written.fetch_add(1, Ordering::Relaxed), 1);
        lane.push(key(3), heap.shared());
        let mut out = with alloc = heap.alloc() { crate::guarded::Scratch::new() };
        with alloc = heap.alloc() { lane.drain(&mut out); }
        assert_eq!(out.as_slice(), &[key(1)]);
        let chunk = lane.chunks.first().and_then(PublishOnce::get).expect("first chunk");
        assert!(chunk.get(1).expect("reserved slot").set(key(2)).is_ok());
        with alloc = heap.alloc() { lane.drain(&mut out); }
        assert_eq!(out.as_slice(), &[key(1), key(2), key(3)]);
    }

    #[test]
    fn hit_program_air_log_records_and_drains_incrementally_lock_free() {
        let heap = blaze_own::testing::heap();
        let shared = heap.shared();
        let alloc = heap.alloc();
        let log = HitProgramAirLog::new_in(shared);

        let key_of = |i: u32| -> blaze_cas::Key {
            let mut b = [0u8; 32];
            b[0] = i.to_le_bytes()[0] & 15;
            b[1..5].copy_from_slice(&i.to_le_bytes());
            blaze_cas::Key(blaze_ids::ContentId(b))
        };

        for i in 0..300 {
            log.record(key_of(i));
        }
        let mut drained = with alloc = alloc { crate::guarded::Scratch::new() };
        with alloc = alloc { log.drain(&mut drained); }
        assert_eq!(drained.len(), 300);

        // Second drain with no new records yields 0 keys.
        let mut empty = with alloc = alloc { crate::guarded::Scratch::new() };
        with alloc = alloc { log.drain(&mut empty); }
        assert!(empty.is_empty());

        // Incremental wave after drain yields only newly recorded keys across chunk rollovers.
        for i in 300..500 {
            log.record(key_of(i));
        }
        with alloc = alloc { log.drain(&mut empty); }
        assert_eq!(empty.len(), 200);
        with alloc = alloc { drained.extend_from_slice(&empty); }
        drained.sort_unstable_by_key(|k| k.0.0);
        for i in 0..500u32 {
            assert!(drained.binary_search_by_key(&key_of(i).0.0, |k| k.0.0).is_ok());
        }
    }
}
