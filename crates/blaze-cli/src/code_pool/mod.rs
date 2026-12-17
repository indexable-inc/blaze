//! THE ONE canonical codegen / JIT worker pool home for `blaze-cli` (Rules 14, 18, 20, 30, 74).
//!
//! Unites all five codegen / JIT worker pools under a single sealed [`Maker`](blaze_ladder::run::make_one::Maker)
//! construction gate ([`permit::PoolGrant`]):
//!
//! 1. `build/walk` (standalone AOT reachability walk) -> [`CodePool::run_walk`]
//! 2. `native_module_compile` (proc-macro & `build.rs` self-compilation) -> [`CodePool::run_walk`]
//! 3. `own_process` (Tier-0 JIT + persistent per-epoch Tier-1 opt tier-up) ->
//!    [`CodePool::start_tiered_jit`]
//! 4. `test_drive` (multi-suite parallel test serving) -> [`CodePool::start_multi_suite`]
//! 5. `test_bins` (`CARGO_BIN_EXE_*` helper binary serving, sharing the same [`MultiSuitePool`]) ->
//!    [`CodePool::start_multi_suite`]
//!
//! Coordinator / serial makers go through [`CodePool::serial_maker`] /
//! [`CodePool::serial_maker_of_roots`], ensuring `Maker::of_start` lives at exactly ONE site
//! (`crates/blaze-cli/src/code_pool/worker.rs`).

pub(crate) mod body_cache;
pub(crate) mod permit;
pub(crate) mod procs;
pub(crate) mod progress;
mod reachable_wave;
pub(crate) mod sched;
pub(crate) mod worker;

pub(crate) use blaze_cli_core::{failure, telemetry};
pub(crate) use body_cache::{
    BUILT_LIR_CACHE_MAGIC, BlzlirBodyCache, DepBodyIrPool, DepBodyIrRecord, DepBodyIrWriteback,
    LIR_SCRATCH_FRAME_RESERVE, LirKeyCtx, decode_built_lir_in, scan_blzlir_direct_callees,
};
#[cfg(test)]
pub(crate) use body_cache::{compile_blzlir_to_opt_in, encode_built_lir_in};
pub(crate) use failure::{FailurePolicy, WalkFailureCollector};
pub(crate) use permit::PoolGrant;
pub(crate) use procs::{
    PROCS_HAND_WAIT, PROCS_WAIT, PoolClock, ProcsAnswer, ProcsRelayError, ProcsSide,
    WorkerProcsClient, WorkerProcsRelay,
};
pub(crate) use progress::{
    ActiveWorkerSlots, ProgressReporter, WalkProgress, format_item_short_label, format_slot_label,
    write_short_path,
};
pub(crate) use telemetry::{
    ActivePhaseGuard, ActiveTelemetryGuard, BuildPhase, BuildTelemetry, PhaseSnapshot, SpanLabel,
    active_telemetry_snapshot, enter_active_phase, format_heartbeat_line,
    format_profile_phase_line,
};
pub(crate) use reachable_wave::{Locality, ReachableRoots, ReachableWave};
pub(crate) use sched::{
    BatchWalkBegin, BatchWalkConfig, BatchWalkDriver, BatchWalkHost, CachedLirTierDriver,
    CachedLirTierPool, INTERACTIVE_HAND_WAIT, MAX_QUEUED_PER_WORKER, MAX_WORKERS, MultiSuiteConfig,
    MultiSuiteDriver, MultiSuiteError, MultiSuitePool, PER_WORKER_IN_FLIGHT, STEAL_LOW_WATER,
    SUITE_CODE_WAIT, SUITE_MOST_ASKS, SUITE_MOST_KEPT, SuiteAsker, TieredJitDriver, TieredJitError,
    TieredJitPool, WALK_END_WAIT, WALK_HAND_WAIT, WALK_RECV_SLICE, WORKER_SCRATCH,
};
pub(crate) use worker::{
    CachedLirWork, CompileError, CompileOutcome, CompileRequest, CompileSuccess, LirKeySpec,
    RunCratesSource, SUITE_WORKER_MOST_MAKERS, SerialMaker, SuiteFront, SuiteRequest, SuiteSource,
    TierUpOutcome, TierUpWork, VerifyCandidate, WorkerEpochParts, WorkerInitError, WorkerSource,
    WorkerVerify, cross_walk_error, panicked_refusal,
};

use blaze_ladder::body_ids::{BodyIds, Form, Make, One, Scratch, Walk, WalkError};
use blaze_ladder::code_records::{Builder, CodeStore};
use blaze_ladder::front2::program::WorldImage;
use blaze_ladder::front2::program::lazy::SharedLazyFrontHandle;
use blaze_ladder::run::make_one::export_lto::ExportLtoMachine;
use blaze_ladder::run::make_one::{EmitMode, MakeWatch, NamesRecords, RecordsProgram, Typing};
use blaze_ladder::run::special::{MakerStart, Roots};
use blaze_mem::Arena;
use blaze_own::{Alloc, Heap, SharedAlloc};
use blaze_run::jit_sched::JitConfig;
use blaze_typeck::ItemKey;
use bstd::clock::Clock;
use bstd::cx::Cx;
use bstd::fs::{Dir, ReadWrite};
use bstd::task::Scope;

use crate::engine_body_record::SyncTypedFrom;
use crate::job_texts::Procs;

/// Keep adjacent worker queues independent, including their parking state.
type PoolQueue<T> = blaze_own::CachePadded<bstd::sync::chan::OwnedChan<T, SharedAlloc<'static>>>;

fn pool_queue<T>(
    name: &'static str,
    capacity: core::num::NonZeroUsize,
    shared: SharedAlloc<'static>,
) -> PoolQueue<T> {
    blaze_own::CachePadded::new(bstd::sync::chan::owned(name, capacity, shared))
}

/// Narrow public facade for every codegen / JIT worker pool and serial maker in `blaze-cli`.
pub(crate) struct CodePool;

impl CodePool {
    /// Runs a parallel work-stealing batch closure walk over [`BatchWalkDriver`]
    /// (`build/walk` and `native_module_compile`).
    #[expect(
        clippy::too_many_arguments,
        reason = "entry point for batch closure walks forwarding directly to BatchWalkDriver::run"
    )]
    pub(crate) fn run_walk<S, H>(
        cx: &Cx,
        clock: &Clock,
        source: &S,
        shared_front: &SharedLazyFrontHandle,
        procs: Procs<'_>,
        config: BatchWalkConfig,
        next_row: &mut usize,
        progress: WalkProgress<'_>,
        host: &mut H,
        alloc: Alloc<'_>,
        heap: &'static Heap,
    ) -> Result<(), H::Error>
    where
        S: WorkerSource,
        H: BatchWalkHost<S::Grant, S::PendingBatch>,
    {
        BatchWalkDriver::run(
            cx,
            clock,
            source,
            shared_front,
            procs,
            config,
            next_row,
            progress,
            host,
            alloc,
            heap,
        )
    }

    /// Spawns a live tiered JIT worker pool (Tier-0 compile workers + persistent per-epoch Tier-1
    /// opt tier-up workers) over [`TieredJitDriver`] (`own_process`).
    #[expect(
        clippy::too_many_arguments,
        reason = "entry point for tiered JIT worker pool forwarding directly to TieredJitDriver::start"
    )]
    pub(crate) fn start_tiered_jit<'s, 'p, 'n, 't, S>(
        cx: &'s Cx,
        scope: &'s Scope<'p>,
        clock: PoolClock<'s>,
        source: &'s S,
        shared_front: &'s SharedLazyFrontHandle,
        procs: Procs<'n>,
        config: JitConfig,
        tier_arena: &'t Arena,
        blzlir_cache: Option<&'s BlzlirBodyCache>,
        machine: ExportLtoMachine,
        collect_sizes: bool,
        wake_override: Option<blaze_own::Arc<bstd::procs::WakePipe, SharedAlloc<'static>>>,
        heap: &'static Heap,
    ) -> Result<TieredJitPool<'s, 'n, 't, S::Grant, S::PendingBatch>, TieredJitError>
    where
        S: WorkerSource + 's,
        'n: 's,
        't: 's,
    {
        TieredJitDriver::start(
            cx,
            scope,
            clock,
            source,
            shared_front,
            procs,
            config,
            tier_arena,
            blzlir_cache,
            machine,
            collect_sizes,
            wake_override,
            heap,
        )
    }

    /// Spawns a zero-frontend Tier-1 opt pool (`FromCachedLir` only) over [`CachedLirTierDriver`]
    /// so warm `Held::Today` runs with cached `BLZLIR03` never wake a cold front end.
    #[expect(
        clippy::too_many_arguments,
        reason = "entry point for zero-frontend cached-LIR Tier-1 pool forwarding directly to CachedLirTierDriver::start"
    )]
    pub(crate) fn start_cached_lir_tier<'s, 'p, 't>(
        cx: &'s Cx,
        scope: &'s Scope<'p>,
        clock: PoolClock<'s>,
        worker_want: usize,
        tier_arena: &'t Arena,
        blzlir_cache: Option<&'s BlzlirBodyCache>,
        machine: ExportLtoMachine,
        wake: blaze_own::Arc<bstd::procs::WakePipe, SharedAlloc<'static>>,
        heap: &'static Heap,
    ) -> Result<CachedLirTierPool<'s, 't>, TieredJitError>
    where
        't: 's,
    {
        CachedLirTierDriver::start(
            cx,
            scope,
            clock,
            worker_want,
            tier_arena,
            blzlir_cache,
            machine,
            wake,
            heap,
        )
    }

    /// Spawns a live multi-suite worker pool over [`MultiSuiteDriver`] shared by `test_drive`
    /// and `test_bins`.
    #[expect(
        clippy::too_many_arguments,
        reason = "entry point for multi-suite pool forwarding directly to MultiSuiteDriver::start"
    )]
    pub(crate) fn start_multi_suite<'s, 'p, 'n, 't>(
        cx: &'s Cx,
        scope: &'s Scope<'p>,
        clock: PoolClock<'s>,
        root: &'s Dir<ReadWrite>,
        suites: &'s [Option<SuiteSource<'s>>],
        typed: SyncTypedFrom<'t>,
        procs: Procs<'n>,
        config: MultiSuiteConfig,
        heap: &'static Heap,
    ) -> Result<MultiSuitePool<'s, 'n>, MultiSuiteError>
    where
        'n: 's,
        't: 's,
    {
        MultiSuiteDriver::start(cx, scope, clock, root, suites, typed, procs, config, heap)
    }

    /// Constructs a sealed single-threaded [`SerialMaker`] from an explicit [`MakerStart`]
    /// through the ONE `Maker::of_start` site in `code_pool::worker`.
    #[expect(
        clippy::too_many_arguments,
        reason = "canonical serial maker constructor forwarding to worker::construct_maker_of_start"
    )]
    pub(crate) fn serial_maker<'n, G, T>(
        names: NamesRecords<'n>,
        entry: Option<ItemKey>,
        start: MakerStart,
        typing: T,
        builder: &Builder,
        watch: Option<MakeWatch<'n>>,
        shared_front: Option<&SharedLazyFrontHandle>,
        lto_lir: Option<(ExportLtoMachine, EmitMode, SharedAlloc<'static>)>,
        export_override_crates: Option<&[usize]>,
        tables: Alloc<'static>,
    ) -> SerialMaker<'n, G, T>
    where
        T: Typing<RecordsProgram<'n>>,
    {
        SerialMaker::new(worker::construct_maker_of_start(
            names,
            entry,
            start,
            typing,
            builder,
            watch,
            shared_front.cloned(),
            lto_lir,
            export_override_crates,
            tables,
            None,
        ))
    }

    /// Runs one serial [`Walk::one`] step sealing `&G` inside [`PoolGrant<G>`] so `PoolGrant`
    /// remains sealed exclusively inside `crate::code_pool` (Rules 30, 73, 74).
    #[expect(
        clippy::too_many_arguments,
        reason = "thin sealed-grant wrapper forwarding directly to Walk::one"
    )]
    pub(crate) fn walk_one<'w, 'a, G, M>(
        walk: &'w mut Walk<'a>,
        row: usize,
        ids: &dyn BodyIds,
        store: &mut dyn CodeStore,
        builder: &Builder,
        producer: &blaze_ids::producer::ProducerId<blaze_ids::producer::CodeBuilder>,
        maker: &mut M,
        grant: &G,
        form: &dyn Form,
        most: usize,
        scratch: &mut Scratch<'a>,
    ) -> Result<One<'w>, WalkError<M::Error>>
    where
        G: Copy,
        M: Make<Grant = PoolGrant<G>>,
    {
        let sealed = PoolGrant::wrap(*grant);
        walk.one(row, ids, store, builder, producer, maker, &sealed, form, most, scratch)
    }

    /// Convenience wrapper over [`CodePool::serial_maker`] reading `roots.maker_start`.
    #[expect(
        clippy::too_many_arguments,
        reason = "canonical serial maker constructor over Roots forwarding to CodePool::serial_maker"
    )]
    pub(crate) fn serial_maker_of_roots<'n, G, T>(
        names: NamesRecords<'n>,
        entry: Option<ItemKey>,
        roots: &Roots<'_>,
        typing: T,
        builder: &Builder,
        watch: Option<MakeWatch<'n>>,
        shared_front: Option<&SharedLazyFrontHandle>,
        lto_lir: Option<(ExportLtoMachine, EmitMode, SharedAlloc<'static>)>,
        export_override_crates: Option<&[usize]>,
        tables: Alloc<'static>,
    ) -> SerialMaker<'n, G, T>
    where
        T: Typing<RecordsProgram<'n>>,
    {
        Self::serial_maker(
            names,
            entry,
            roots.maker_start,
            typing,
            builder,
            watch,
            shared_front,
            lto_lir,
            export_override_crates,
            tables,
        )
    }

    /// Constructs the roots maker with the same optional world as the worker pool.
    #[expect(
        clippy::too_many_arguments,
        reason = "world-aware roots constructor forwarding to worker::construct_maker_of_start"
    )]
    pub(crate) fn serial_maker_of_roots_with_world<'n, G, T>(
        names: NamesRecords<'n>,
        entry: Option<ItemKey>,
        roots: &Roots<'_>,
        typing: T,
        builder: &Builder,
        watch: Option<MakeWatch<'n>>,
        shared_front: Option<&SharedLazyFrontHandle>,
        lto_lir: Option<(ExportLtoMachine, EmitMode, SharedAlloc<'static>)>,
        export_override_crates: Option<&[usize]>,
        tables: Alloc<'static>,
        world: Option<WorldImage<'n>>,
    ) -> SerialMaker<'n, G, T>
    where
        T: Typing<RecordsProgram<'n>>,
    {
        SerialMaker::new(worker::construct_maker_of_start(
            names,
            entry,
            roots.maker_start,
            typing,
            builder,
            watch,
            shared_front.cloned(),
            lto_lir,
            export_override_crates,
            tables,
            world,
        ))
    }
}

#[cfg(test)]
mod tests {
    use blaze_ladder::run::closure::{EpochReset, WorkerEpochBudget};
    use blaze_own::testing::heap;

    use super::{BatchWalkConfig, SuiteFront};

    #[test]
    fn suite_front_reuses_live_arc_and_drops_when_unreferenced() {
        let shared = heap().shared();
        let front = SuiteFront::new(shared, None, None);
        let h1 = front.handle();
        let h2 = front.handle();
        assert!(
            std::sync::Arc::ptr_eq(&h1, &h2),
            "concurrent workers of the same suite must share one SharedLazyFront"
        );
        drop(h1);
        drop(h2);
        // After all strong handles drop, a fresh handle is allocated cleanly (Rule 50).
        let h3 = front.handle();
        assert_eq!(std::sync::Arc::strong_count(&h3), 1);
    }

    #[test]
    fn worker_epoch_budget_distinguishes_continue_soft_and_hard() {
        let budget = WorkerEpochBudget::EXPORT_DEFAULT;
        let reset_at = budget.first_make_reset_at(64 << 20);
        assert_eq!(budget.check(128 << 20, reset_at, 10, 100), EpochReset::Continue);
        assert_eq!(budget.check(reset_at, reset_at, 10, 100), EpochReset::Soft);
        assert_eq!(budget.check(budget.frame_hard_reset_at, reset_at, 10, 100), EpochReset::Hard);
    }

    #[test]
    fn batch_walk_config_defaults_are_bounded() {
        let cfg = BatchWalkConfig::for_workers(8, true);
        assert_eq!(cfg.worker_budget, 8);
        assert!(cfg.collect_sizes);
        assert!(cfg.per_worker_in_flight >= 1);
        assert!(cfg.steal_low_water >= 1);
        assert!(cfg.hand_wait > core::time::Duration::ZERO);
        assert!(cfg.end_wait >= cfg.hand_wait);
    }
}
