//! `blaze export [dir] [-p pkg] [--bin name] [-o output_path] [--workers N] [--stats]`:
//! builds a standalone native AArch64 executable (Mach-O on macOS arm64, ELF PIE on Linux arm64)
//! from the whole-program reachability closure of the selected binary target, powered by
//! `blaze-export`.
//!
//! Flow:
//! 1. Validate CLI flags and check the workspace via `engine_check::check_for_start`.
//! 2. Pick the target binary via `run_package::pick` (`-p`, `--bin`, or workspace defaults).
//! 3. Resolve crates, names records, body ids, and (when present) laid-out native C image +
//!    C exports via `engine_native::export_native_for`.
//! 4. Compute entry roots (`blaze_ladder::run::special::run_roots`, including `lang_start`,
//!    `main`, `personality`, and any C-called Rust exports) and perform a whole-program
//!    reachability walk via `blaze_ladder::body_ids::Walk` over the home `HomeCodeStore`
//!    (gating every row with `RunIds::runnable`).
//! 5. Materialize any code records that carry item-relative source positions (`positions() != 0`)
//!    into position-free canonical `CodeRecord`s using today's names records.
//! 6. Detect Rust thread-local usage (`Space::Tls`, `RowKind::ThreadLocal`, `tls_getter_symbol`,
//!    `tls_desc_symbol`), emit `Special::Getter` and `Special::Ender`, and pass `TlsRuntime`.
//! 7. Call `blaze_export::export` to emit the standalone executable bytes, atomically publish to
//!    the output path via `bstd::fs`, mark executable (`0o755`), and print a concise summary (or
//!    detailed breakdown with `--stats`).

use core::fmt;

use blaze_code::datum::{DatumView, OWN_DATUM, Place as DatumPlace};
use blaze_code::record::{CodeRecord, CodeView, NO_TARGET, PositionPart, Site, SiteKind, Space, Symbol as CodeSymbol, Target};
use blaze_export::{
    Data, DataPlace, DataWord, DeltaRefusal, DeltaResult, Entry, ExportError, ExportLinkTimes,
    ExportRunner, Exported, Function, InitStatic, Panic, Platform, Profile, ProgramIn,
    SequentialExportRunner, SlotTable, SlotTableCodecError, Tier, TlsRuntime,
};
use blaze_hash::{FixedState, Map, MapOpts, Set, SetOpts};
use blaze_ladder::body_ids::{
    self, BodyIds as _, LIR_STUB_MAGIC, LirStubView, RowKind, Scratch, Stepped, Walk, WalkEdgeCache,
};
use blaze_ladder::code_records::{CodeKey, entry_of, statics};
use blaze_ladder::front2::program::lazy::{SharedLazyFront, SharedLazyFrontHandle, SharedLazyFrontStats};
use blaze_ladder::front2::source::NamesSource as _;
use blaze_ladder::run::closure::{EpochReset, SharedTyping, WorkerEpochBudget};
use blaze_ladder::run::make_one::export_lto::{
    ExportLirBuilder, ExportLtoCache, ExportLtoMachine, ExportLtoTimes, LtoProgressSink,
    LtoRowResult, built_lir_cache_key, decode_lto_scc_header, extract_direct_calls,
    optimize_export_all_par_with_calls,
};
use blaze_ladder::run::make_one::{EmitMode, MOST_WALKED, Maker, RecordsProgram, Typing};
use blaze_ladder::run::special::{EntryForm, Roots, Special, make_special, run_roots};
use blaze_ladder::run::RunError;
use blaze_own::{AString, AVec, Alloc, Box, Bump, Erased, SharedAlloc, String, Vec};
use blaze_typeck::ItemKey;
use bstd::Cx;
use bstd::entry::Status;
use bstd::fs::{Content, Durable, Fs, FsError, FsKind, HomeError};
use bstd::mem::Frame;
use bstd::out::Out;
use bstd::path::{Path, PathError};

use crate::body_types::{SyncPackDirs, TreesSeen};
use crate::code_store::HomeCodeStore;
use crate::engine_check::{Standing, check_for_start};
use crate::engine_records::EngineRecords;
use crate::engine_start::{RunProcs, StartError, body_ids, end_procs, start_facts, write_start_profile};
use crate::phases::Phases;
use crate::run_ids::NotRunnable;
use crate::{CliError, program, run_names, run_package};

/// Why engine_export.rs drops an error on purpose ([`bstd::error::ignored`]): one variant per reason.
#[derive(Clone, Copy)]
enum Ignore {
    /// A worker's message could not be sent because the dispatcher closed the done channel: it
    /// ended first (the export already returned its result or its error), so no one waits for it.
    DispatcherEnded,
    /// A worker's send was stopped by the command's cancellation: the dispatcher's own
    /// `cx.check()` ends its wait on the same stop, so it does not wait for this message.
    CommandStopped,
    /// A worker's failure found while ending a run that already returned an error: the first
    /// error is the one the export stops with.
    AfterFailure,
    /// The local LTO cache already keeps a store fault: the first is the one the export returns.
    AfterFirstFault,
    /// Keeping the program's root failed, and the export stops with that error; the toolchain
    /// root's own failure in the same checkpoint is the second one.
    AfterRootFailure,
    /// A worker's result could not be handed in time; the worker sends
    /// `ExportFromWorker::HandStopped` instead, which fails the export naming the row.
    HandStoppedTold,
    /// The LTO LIR batch's own error stands for a worker fault the builder keeps
    /// ([`CliExportLirBuilder::worker_fault`]): the export returns the fault, which names the cause.
    LtoWorkerFaultReturned,
    /// A parallel LTO LIR worker's `RunError` is not `Send`: the coordinator replays the row and
    /// returns its own error for it.
    ReplayedOnCoordinator,
    /// A proc-macro runner answer that was not taken: the caller fails the export with the stop
    /// (or, for a closed channel, the invariant panics).
    ProcsAnswerNotTaken,
    /// The error borrows the export's frame or crate list (`NativeError<'r>`), which the
    /// command's error outlives: its words are the refusal returned.
    KeptAsWords,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::DispatcherEnded => "dispatcher-ended: the done channel was closed by the dispatcher, which ended first; no one waits for the message",
            Ignore::CommandStopped => "command-stopped: the command was cancelled; the dispatcher's own cx.check ends its wait on the same stop",
            Ignore::AfterFailure => "after-failure: a worker's failure found while ending an export that already stopped with an error; the first error is returned",
            Ignore::AfterFirstFault => "after-first-fault: the local LTO cache already keeps a store fault, which the export returns; a later one adds nothing",
            Ignore::AfterRootFailure => "after-root-failure: keeping the program root failed and the export stops with it; the toolchain root's failure in the same checkpoint is the second",
            Ignore::HandStoppedTold => "hand-stopped-told: a worker's result was not taken in time; the worker sends HandStopped instead, which fails the export naming the row",
            Ignore::LtoWorkerFaultReturned => "lto-worker-fault-returned: the LTO LIR batch error stands for a worker fault the builder keeps; the export returns that fault, which names the cause",
            Ignore::ReplayedOnCoordinator => "replayed-on-coordinator: a parallel LTO LIR worker's RunError is not Send; the coordinator replays the row and returns its own error",
            Ignore::ProcsAnswerNotTaken => "procs-answer-not-taken: the proc-macro runner answer was not taken; the stop it returns fails the export",
            Ignore::KeptAsWords => "kept-as-words: the export's refusal holds the error's words, which are returned: the error borrows the export's frame or crate list (`NativeError<'r>`) and the command's error outlives both",
        }
    }
}

/// Virtual reservation for the export bump frame (native C image layout and long-lived
/// `ProgramIn` slices: symbol names, materialized positionless records, and datum word/outside
/// tables). On 64-bit platforms `Frame::with_reserve` reserves virtual address space only (zero
/// physical pages / zero RSS until touched), so 16 GiB prevents premature bump exhaustion on
/// 100k+ function binaries (`blaze-cli`, `reth`, `tempo`) while transient walk, LTO, assemble,
/// and delta-link buffers live on resettable scratch frames or `Heap`/`SharedAlloc`.
const EXPORT_FRAME_RESERVE: usize = 16 << 30;

/// Virtual reservation for the reusable per-row walk scratch frame (`record_verified_made`,
/// `Walk::record_edges`, and unbuilt stub encoding). Reset before each use and trimmed above
/// [`WALK_ROW_SCRATCH_TRIM`] so walk-phase transient memory stays O(1) (Rule 18).
const WALK_ROW_SCRATCH_FRAME: usize = 16 << 20;
const WALK_ROW_SCRATCH_TRIM: usize = 4 << 20;
const WALK_ROW_SCRATCH_KEEP: usize = 1 << 20;

/// Virtual reservation for the short-lived Mach-O delta read frame holding the previous executable
/// and `.blaze-slots` sidecar only during `try_macho_delta_link` (dropped immediately upon return
/// so a fallback full link never holds duplicate image bytes in RAM; untouched pages cost zero RSS).
const DELTA_READ_FRAME_RESERVE: usize = 5 << 30;

/// Resets `scratch` for the next row and trims excess committed pages above
/// [`WALK_ROW_SCRATCH_TRIM`] back to [`WALK_ROW_SCRATCH_KEEP`] (Rule 18).
#[inline]
fn reset_row_scratch(scratch: &mut Frame) {
    scratch.reset();
    if scratch.committed() > WALK_ROW_SCRATCH_TRIM {
        scratch.trim(WALK_ROW_SCRATCH_KEEP);
    }
}

/// Cold misses handled serially before spinning up parallel codegen workers so warm no-op builds
/// and single-function edits pay zero worker/frame startup overhead.
const EXPORT_PAR_MIN_MISSES: usize = 4;
const EXPORT_PROCS_WAIT: core::time::Duration = core::time::Duration::from_secs(60);

/// Bounded number of newly staged `CodeRecord` / `BLZLIR02` puts accumulated during
/// `walk_remaining_parallel` before committing `Lent` so mid-walk cancellation, deadline, or
/// panic never discards minutes of freshly compiled records (Rule 18).
const EXPORT_PUT_FLUSH_BATCH: usize = 4096;

/// Program root shape domain for `blaze build --release` / `--standalone`
/// (`start_list::ListName::of` -> `RootName::program`), distinct from `engine_start.rs`'s
/// `RUN_SHAPE` so `blaze build`'s release-profile code root and `blaze run`'s dev-profile code +
/// start-list root never overwrite or unroot each other.
const BUILD_SHAPE: &str = "blaze build: the code of a program 1";

/// Disjoint program root shape domain for default JIT-on-call `blaze build`'s minimal boot tables
/// (`RunIds`, `NativeImage`, `BPG1` PGO), so default `blaze build` never overwrites or unroots
/// either `RUN_SHAPE`'s JIT code/start-list root or `BUILD_SHAPE`'s AOT release code root.
const JIT_BUILD_SHAPE: &str = "blaze build: jit boot tables 1";

/// Computes the checkout-independent program root shape for `blaze build` (`RootName::program`).
/// Distinct from `engine_start.rs`'s `RUN_SHAPE`, and includes `(workspace, program_crate,
/// package, bin, root)` without any checkout path so two unrelated workspaces with the same
/// package/bin/root stay disjoint while two worktrees of the same repository share one root
/// (rules 25, 30, 36).
pub(crate) fn build_program_shape(
    picked: &run_package::Program<'_>,
    workspace: Option<blaze_ids::ContentId>,
    program_crate: blaze_id::CrateItemKey,
) -> blaze_ids::ContentId {
    let mut h = blaze_ids::Hasher::new(BUILD_SHAPE);
    match workspace {
        Some(id) => {
            h.update(&[1]);
            h.id(&id);
        }
        None => {
            h.update(&[0]);
        }
    }
    h.id(&program_crate.0);
    h.part(picked.package.as_bytes());
    h.part(picked.bin.as_bytes());
    h.part(picked.root.as_bytes());
    h.finish()
}

/// Outcome of persisting `blaze build`'s closing program and toolchain roots.
struct ExportRootsKept {
    program: Result<crate::store::roots::Rooted<crate::store::roots::Program>, crate::store::roots::RootError>,
    toolchain: Result<Option<crate::store::roots::Rooted<crate::store::roots::Toolchain>>, crate::store::roots::RootError>,
}

/// Roots the program's reached non-toolchain code + `RunIds` table (`keep_program`) and any newly
/// emitted toolchain code (`keep_toolchain`) before the command's closing store commit.
fn keep_export_roots<D: blaze_core::Driver>(
    lent: &blaze_cas::plain::Lent<D, crate::store::plain_place::StoreAlloc>,
    today: &crate::start_list::Today,
    toolchain: blaze_toolchain::ToolchainId,
    walked: &[blaze_cas::Key],
    toolchain_made: &[blaze_cas::Key],
) -> ExportRootsKept {
    let program = crate::store::roots::keep_program(lent, today, None, walked).map(|(rooted, _)| rooted);
    let toolchain = crate::store::roots::keep_toolchain(lent, toolchain, toolchain_made, &[]);
    ExportRootsKept { program, toolchain }
}

/// Maximum in-memory `BLZLIR02` payload bytes kept across `walk -> export_lto_all` before
/// spilling newly built LIR entries directly to `Namespace::LOCAL` (Rule 18: bounded RAM,
/// zero CAS write-then-read round-trip on cold `--release`).
const MAX_INMEM_LIR_BYTES: usize = 512 << 20;

/// Bounded in-memory slab holding walk-built `BLZLIR02` payloads until `export_lto_all` finishes,
/// eliminating synchronous `lent.put`/`lent.commit` stalls on the walk coordinator thread and
/// eliminating cold CAS write-then-read round-trips during LTO (Rule 16, Rule 18).
struct InMemLirSlab {
    entries: Map<[u8; 32], (bool, Vec<u8, SharedAlloc<'static>>), FixedState, SharedAlloc<'static>>,
    total_bytes: usize,
    max_bytes: usize,
    shared: SharedAlloc<'static>,
}

impl InMemLirSlab {
    fn new_in(max_bytes: usize, shared: SharedAlloc<'static>) -> Self {
        Self {
            entries: Map::new(MapOpts { hasher: FixedState, alloc: shared, capacity: Some(1024) }),
            total_bytes: 0,
            max_bytes,
            shared,
        }
    }

    /// Inserts `(key, is_toolchain, bytes)` if capacity allows, returning `None` when retained (or
    /// already present) and `Some(bytes)` when the slab budget would be exceeded so the caller can
    /// spill directly to `lent`.
    fn insert(
        &mut self,
        key: [u8; 32],
        is_toolchain: bool,
        bytes: Vec<u8, SharedAlloc<'static>>,
    ) -> Option<Vec<u8, SharedAlloc<'static>>> {
        if self.entries.contains_key(&key) {
            return None;
        }
        let next_bytes = self.total_bytes.saturating_add(bytes.len());
        if next_bytes > self.max_bytes {
            return Some(bytes);
        }
        self.total_bytes = next_bytes;
        self.entries.insert(key, (is_toolchain, bytes));
        None
    }

    #[inline]
    fn get(&self, key: &[u8; 32]) -> Option<&[u8]> {
        self.entries.get(key).map(|(_, bytes)| bytes.as_slice())
    }

    #[inline]
    fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Batch-persists all retained `BLZLIR02` payloads into `Namespace::LOCAL` in deterministic
    /// ascending key order (Rule 25) and records their GC roots before dropping the slab to
    /// reclaim RAM prior to linking.
    fn drain_persist_into<'a, D: blaze_core::Driver>(
        mut self,
        lent: &blaze_cas::plain::Lent<D, crate::store::plain_place::StoreAlloc>,
        dep_typed_program: &mut AVec<'a, blaze_cas::Key>,
        dep_typed_toolchain: &mut AVec<'a, blaze_cas::Key>,
        frame: &Frame,
        heap: &'static blaze_own::Heap,
    ) -> Result<usize, CliError> {
        if self.entries.is_empty() {
            return Ok(0);
        }
        let mut keys: Vec<[u8; 32], SharedAlloc<'static>> = Vec::with_capacity_in(self.entries.len(), self.shared);
        for (&key, _) in self.entries.iter() {
            keys.push(key);
        }
        keys.sort_unstable();
        let mut persisted = 0usize;
        for key in keys {
            if let Some((is_toolchain, bytes)) = self.entries.remove(&key) {
                persist_walk_built_lir_keyed(
                    lent,
                    key,
                    is_toolchain,
                    bytes.as_slice(),
                    dep_typed_program,
                    dep_typed_toolchain,
                    frame,
                    heap,
                )?;
                persisted = persisted.saturating_add(1);
            }
        }
        Ok(persisted)
    }
}

/// Flushes buffered parallel-worker `WorkerTypedBatch`es into `lent` in a single post-walk batch,
/// deduplicating repeated dependency/toolchain `Typed` keys across workers so the walk coordinator
/// performs zero synchronous CAS writes during parallel codegen (Rule 16).
fn flush_worker_typed_batches<'a, D: blaze_core::Driver>(
    lent: &blaze_cas::plain::Lent<D, crate::store::plain_place::StoreAlloc>,
    batches: &mut Vec<crate::engine_body_record::WorkerTypedBatch, SharedAlloc<'static>>,
    dep_typed_program: &mut AVec<'a, blaze_cas::Key>,
    dep_typed_toolchain: &mut AVec<'a, blaze_cas::Key>,
    frame: &Frame,
    heap: &'static blaze_own::Heap,
) -> Result<(), CliError> {
    if batches.is_empty() {
        return Ok(());
    }
    let shared = heap.shared();
    let mut seen_puts: Set<[u8; 32], FixedState, SharedAlloc<'static>> =
        Set::new(SetOpts { hasher: FixedState, alloc: shared, capacity: Some(batches.len().saturating_mul(8)) });
    for batch in batches.drain(..) {
        dep_typed_program.extend_from_slice(batch.hit_program.as_slice());
        dep_typed_toolchain.extend_from_slice(batch.hit_toolchain.as_slice());
        for put in batch.puts {
            let cas_key = blaze_cas::Key(put.key.0);
            if !seen_puts.insert(put.key.0.0) {
                match put.class {
                    blaze_ladder::code_records::CodeClass::Program => dep_typed_program.push(cas_key),
                    blaze_ladder::code_records::CodeClass::Toolchain if crate::store::TRUSTED_BUILDER => {
                        dep_typed_toolchain.push(cas_key);
                    }
                    blaze_ladder::code_records::CodeClass::Toolchain => {}
                }
                continue;
            }
            let wrote = crate::engine_body_record::put_dep_typed_if_absent(lent, put.key, put.class, put.bytes.as_slice())
                .map_err(|why| box_err(ExportCliError::KeepStore { class: "dep/toolchain typed body", why }, heap))?;
            match put.class {
                blaze_ladder::code_records::CodeClass::Program => dep_typed_program.push(cas_key),
                blaze_ladder::code_records::CodeClass::Toolchain if wrote || crate::store::TRUSTED_BUILDER => {
                    dep_typed_toolchain.push(cas_key);
                }
                blaze_ladder::code_records::CodeClass::Toolchain => {}
            }
        }
    }
    Ok(())
}

/// Maximum in-memory newly encoded dep/toolchain `BZIR01` payload bytes retained for same-build
/// reuse across workers and LTO before spilling only to post-walk CAS persistence (Rule 18).
const MAX_INMEM_DEP_BZIR_BYTES: usize = 64 << 20;

/// Maximum distinct `ItemKey`s tracked in [`DepBodyIrPool`]'s single-attempt dedup set (Rule 18).
const MAX_DEP_BZIR_ATTEMPTED: usize = 131_072;

struct DepBodyIrPoolInner {
    attempted: Set<ItemKey, FixedState, SharedAlloc<'static>>,
    bytes: Map<
        ItemKey,
        blaze_own::Arc<Vec<u8, SharedAlloc<'static>>, SharedAlloc<'static>>,
        FixedState,
        SharedAlloc<'static>,
    >,
    total_bytes: usize,
}

/// Thread-safe, bounded per-build cache and single-attempt gate for newly encoded `core`/`std`/dep
/// `BZIR01` unified body IR records so parallel workers encode each missing `ItemKey` at most once
/// and immediately share verified `BZIR01` bytes with sibling workers and LTO (Rules 11, 16, 18, 25).
struct DepBodyIrPool {
    inner: blaze_core::lock::ReadLock<DepBodyIrPoolInner>,
    shared: SharedAlloc<'static>,
}

impl DepBodyIrPool {
    fn new_in(shared: SharedAlloc<'static>) -> Self {
        Self {
            inner: blaze_core::lock::ReadLock::new(
                "blaze build: dep bzir01 pool",
                DepBodyIrPoolInner {
                    attempted: Set::new(SetOpts { hasher: FixedState, alloc: shared, capacity: Some(1024) }),
                    bytes: Map::new(MapOpts { hasher: FixedState, alloc: shared, capacity: Some(1024) }),
                    total_bytes: 0,
                },
            ),
            shared,
        }
    }

    /// Claims one-shot encoding ownership for `item`; returns `false` if already attempted or at cap.
    fn try_claim(&self, item: ItemKey) -> bool {
        {
            let guard = self.inner.read();
            if guard.attempted.contains(&item) || guard.attempted.len() >= MAX_DEP_BZIR_ATTEMPTED {
                return false;
            }
        }
        let mut guard = self.inner.write();
        if guard.attempted.len() >= MAX_DEP_BZIR_ATTEMPTED {
            return false;
        }
        guard.attempted.insert(item)
    }

    /// Publishes verified `BZIR01` bytes for `item` into the bounded in-memory pool for same-build
    /// reuse across subsequent monomorphizations and LTO rows.
    fn insert_bytes(&self, item: ItemKey, data: &[u8]) {
        let mut guard = self.inner.write();
        if guard.bytes.contains_key(&item) {
            return;
        }
        let next_total = guard.total_bytes.saturating_add(data.len());
        if next_total > MAX_INMEM_DEP_BZIR_BYTES {
            return;
        }
        let mut copy = Vec::with_capacity_in(data.len(), self.shared);
        copy.extend_from_slice(data);
        guard.bytes.insert(item, blaze_own::Arc::new_in(copy, self.shared));
        guard.total_bytes = next_total;
    }

    /// Returns a zero-copy shared handle to a newly encoded `BZIR01` buffer for `item`, if cached.
    fn get(&self, item: ItemKey) -> Option<blaze_own::Arc<Vec<u8, SharedAlloc<'static>>, SharedAlloc<'static>>> {
        let guard = self.inner.read();
        guard.bytes.get(&item).map(blaze_own::Arc::clone)
    }
}

/// Flushes buffered parallel-worker `core`/`std`/dependency `BZIR01` records into `Namespace::LOCAL`
/// in deterministic ascending key order (Rule 25), deduplicating keys and registering exact program /
/// toolchain GC roots without blocking the walk coordinator during parallel codegen (Rule 16).
fn flush_dep_body_ir_puts<'a, D: blaze_core::Driver>(
    lent: &blaze_cas::plain::Lent<D, crate::store::plain_place::StoreAlloc>,
    puts: &mut Vec<crate::parallel_walk::NativeDepBodyIr, SharedAlloc<'static>>,
    dep_typed_program: &mut AVec<'a, blaze_cas::Key>,
    dep_typed_toolchain: &mut AVec<'a, blaze_cas::Key>,
    frame: &Frame,
    heap: &'static blaze_own::Heap,
) -> Result<(), CliError> {
    if puts.is_empty() {
        return Ok(());
    }
    puts.sort_unstable_by_key(|p| p.key.0.0);
    let mut prev: Option<[u8; 32]> = None;
    for put in puts.drain(..) {
        if prev == Some(put.key.0.0) {
            continue;
        }
        prev = Some(put.key.0.0);
        if lent.uncommitted_bytes() > crate::store::plain_place::COMMIT_BYTES {
            lent.commit()
                .map_err(|why| box_err(ExportCliError::KeepStore { class: "dep/toolchain BZIR01 body", why }, heap))?;
        }
        let exists = lent
            .tag_of(&put.key)
            .map_err(|why| box_err(ExportCliError::KeepStore { class: "dep/toolchain BZIR01 body", why }, heap))?;
        let wrote = if exists.is_some() {
            false
        } else {
            let ns = crate::engine_body_record::namespace_for_class(put.class);
            lent.put(
                &put.key,
                ns,
                blaze_keyed::kind::ReservedTag::Drive.tag(),
                put.bytes.as_slice(),
            )
            .map_err(|why| box_err(ExportCliError::KeepStore { class: "dep/toolchain BZIR01 body", why }, heap))?;
            true
        };
        match put.class {
            blaze_ladder::code_records::CodeClass::Program => dep_typed_program.push(put.key),
            blaze_ladder::code_records::CodeClass::Toolchain if wrote || crate::store::TRUSTED_BUILDER => {
                dep_typed_toolchain.push(put.key);
            }
            blaze_ladder::code_records::CodeClass::Toolchain => {}
        }
    }
    Ok(())
}

/// Persists a parallel export worker's newly typechecked dependency/toolchain `Checked` records
/// into `lent` and records program-class hits/writes and newly written toolchain keys for closing
/// GC root registration.
fn persist_worker_typed_batch<'a, D: blaze_core::Driver>(
    lent: &blaze_cas::plain::Lent<D, crate::store::plain_place::StoreAlloc>,
    batch: Option<crate::engine_body_record::WorkerTypedBatch>,
    dep_typed_program: &mut AVec<'a, blaze_cas::Key>,
    dep_typed_toolchain: &mut AVec<'a, blaze_cas::Key>,
    heap: &'static blaze_own::Heap,
) -> Result<(), CliError> {
    let Some(batch) = batch else { return Ok(()) };
    dep_typed_program.extend_from_slice(batch.hit_program.as_slice());
    dep_typed_toolchain.extend_from_slice(batch.hit_toolchain.as_slice());
    for put in batch.puts {
        let cas_key = blaze_cas::Key(put.key.0);
        let wrote = crate::engine_body_record::put_dep_typed_if_absent(lent, put.key, put.class, put.bytes.as_slice())
            .map_err(|why| box_err(ExportCliError::KeepStore { class: "dep/toolchain typed body", why }, heap))?;
        match put.class {
            blaze_ladder::code_records::CodeClass::Program => dep_typed_program.push(cas_key),
            blaze_ladder::code_records::CodeClass::Toolchain if wrote || crate::store::TRUSTED_BUILDER => {
                dep_typed_toolchain.push(cas_key);
            }
            blaze_ladder::code_records::CodeClass::Toolchain => {}
        }
    }
    Ok(())
}

/// Surfaces any main-thread typed-record persistence error, restores any concurrently swept
/// entries in `codes`, roots all reached `CodeRecord`s and persisted dep/toolchain `Typed` keys
/// (`keep_program` / `keep_toolchain`), and commits `lent` immediately if any puts or roots are
/// uncommitted.
///
/// Called **immediately after the reachability walk finishes** (before LTO and
/// `blaze_export::export()`) and again before `blaze_export::export()` if LTO/TLS emitted extra
/// entries, so a linker/LTO/output failure never discards compiled `CodeRecord`s or `Typed`
/// batches, and unlent store arena chunks are freed before linking.
#[expect(clippy::too_many_arguments, reason = "export root checkpoint joins code store, dep/toolchain typed keys, and local LTO cache keys")]
fn checkpoint_export_roots<D: blaze_core::Driver>(
    lent: &blaze_cas::plain::Lent<D, crate::store::plain_place::StoreAlloc>,
    today: &crate::start_list::Today,
    toolchain: blaze_toolchain::ToolchainId,
    codes: &mut HomeCodeStore<'_, D>,
    typed: &crate::engine_body_record::StoreTyped<'_>,
    dep_typed_program: &[blaze_cas::Key],
    dep_typed_toolchain: &[blaze_cas::Key],
    extra_program_roots: &[blaze_cas::Key],
    heap: &'static blaze_own::Heap,
) -> Result<(), CliError> {
    if let Some(why) = typed.persist_error() {
        return Err(box_err(ExportCliError::KeepStore { class: "dep/toolchain typed body", why: why.clone() }, heap));
    }
    codes.ensure_persisted().map_err(|why| box_err(ExportCliError::KeepCode(why), heap))?;
    let mut walked = codes.reached();
    let mut toolchain_made = codes.toolchain_made();
    walked.extend_from_slice(typed.kept_program());
    walked.extend_from_slice(dep_typed_program);
    walked.extend_from_slice(extra_program_roots);
    toolchain_made.extend_from_slice(typed.kept_toolchain());
    toolchain_made.extend_from_slice(dep_typed_toolchain);
    let ExportRootsKept { program: program_kept, toolchain: toolchain_kept } = keep_export_roots(lent, today, toolchain, &walked, &toolchain_made);
    match (program_kept, toolchain_kept) {
        (Ok(_), Ok(_)) => {}
        (Err(why), toolchain_kept) => {
            if let Err(later) = toolchain_kept {
                bstd::error::ignored(later, Ignore::AfterRootFailure);
            }
            return Err(box_err(ExportCliError::KeepRoots { class: "program code", why }, heap));
        }
        (Ok(_), Err(why)) => return Err(box_err(ExportCliError::KeepRoots { class: "toolchain code", why }, heap)),
    }
    if lent.needs_commit() {
        lent.commit().map_err(|why| box_err(ExportCliError::KeepStore { class: "store commit", why }, heap))?;
    }
    Ok(())
}

/// Why `blaze export` stopped before writing a valid executable, naming the thing (rule 19).
#[derive(Debug)]
pub enum ExportCliError {
    /// This host architecture/OS has no native executable writer in `blaze-export`.
    UnsupportedHost,
    /// Could not reserve the export scratch frame.
    Frame,
    /// Native C image layout or export resolution failed.
    Native { shown: AString<'static> },
    /// Building the code builder configuration failed.
    Builder(crate::run_parent::ParentError),
    /// Computing the program's entry roots failed.
    Roots { shown: AString<'static> },
    /// A reached workspace body did not check clean (the call/reachability gate, D151).
    NotChecked {
        krate: AString<'static>,
        function: ItemKey,
        symbol: [u8; 32],
        row: usize,
        reached: usize,
        compiled: usize,
        cached: usize,
        why: NotRunnable,
    },
    /// Stepping an instance/static/TLS row in the reachability walk failed.
    Walk { symbol: [u8; 32], shown: AString<'static> },
    /// Parallel code worker `worker` could not make its names records (run_names.rs `names_in`),
    /// so the jobs queued to it would never finish: the export stops with its error.
    WorkerNames { worker: usize, why: run_names::NamesInError },
    /// Parallel code worker `worker`'s epoch frame could not be reserved: as `WorkerNames`.
    WorkerFrame { worker: usize, why: bstd::mem::MemError },
    /// Parallel code worker `worker`'s result for walk row `row` was not taken by the dispatcher
    /// within `EXPORT_HAND_WAIT` (`stopped`): the row has no result, so the export stops.
    WorkerHand { worker: usize, row: usize, stopped: bstd::Stopped },
    /// A parallel LTO LIR worker failed (its names records, its frame, its task, or a proc-macro
    /// runner answer it was owed): the rows given to it have no LIR, so the export stops.
    LtoWorker(LirWorkerFault),
    /// The proc-macro runner answer for code worker `worker` was not taken within
    /// `EXPORT_HAND_WAIT` (`stopped`): the worker's wait ends and its names records fail.
    ProcsAnswer { worker: usize, stopped: bstd::Stopped },
    /// Whole-program cross-function LIR inlining and LTO emission failed.
    Lto { shown: AString<'static> },
    /// The local LTO cache's store refused (the first fault of the run, [`LtoCacheFault`]).
    LtoCache(LtoCacheFault),
    /// Making a special record (TLS getter or ender) failed.
    Special { what: &'static str, shown: AString<'static> },
    /// Reading a code or datum entry from the store failed.
    Store { symbol: [u8; 32], shown: AString<'static> },
    /// The store refused the read of the post-LTO record of `symbol` (`LtoCached` row).
    StoreRead { symbol: [u8; 32], why: blaze_cas::plain::LentError },
    /// Loading or saving the export's verified-body cache failed (`at`: `load` or `save`).
    VerifiedCache { at: &'static str, why: crate::test_cache::CacheError },
    /// A code or datum entry was missing from the store right after stepping.
    MissingEntry { symbol: [u8; 32] },
    /// Decoding a code entry, code record, or datum record failed.
    Decode { symbol: [u8; 32], what: &'static str, shown: AString<'static> },
    /// Resolving an item-relative source position row failed.
    Position { symbol: [u8; 32], shown: AString<'static> },
    /// Materializing a position-free code record failed.
    Materialize { symbol: [u8; 32], shown: AString<'static> },
    /// `blaze_export::export` refused the program.
    Export(ExportError),
    /// Decoding or validating a `mode=jit-exec` manifest failed.
    JitManifest { shown: AString<'static> },
    /// Preparing or patching the JIT-on-call launcher executable failed.
    JitLauncher { shown: AString<'static> },
    /// The launcher beside the running blaze could not be named (own_process.rs `launcher_beside`).
    LauncherBeside(crate::own_process::OwnError),
    /// Reading the cross-run `BPG1` PGO profile failed: the store's refusal or the record's.
    Pgo(crate::pgo_store::PgoStoreError),
    /// Persisting the closing program or toolchain store root failed (Rule 3: never silently drop roots).
    KeepRoots { class: &'static str, why: crate::store::roots::RootError },
    /// The store refused a write or a commit that keeps the export's records (`class` names
    /// which: dep/toolchain typed bodies, the walk's LTO LIR cache, the closing commit).
    KeepStore { class: &'static str, why: blaze_cas::plain::LentError },
    /// The code store could not show its program code entries persisted.
    KeepCode(blaze_ladder::code_records::StoreError),
    /// Invalid output path supplied via `-o` / `--output`.
    BadOutputPath { path: AString<'static>, why: OutputPathIssue },
    /// Opening the output folder failed.
    OutputHome(HomeError),
    /// Output path validation failed.
    OutputPath(PathError),
    /// Reading a previous output executable or `.blaze-slots` sidecar failed (Rule 3).
    ReadOutput(FsError),
    /// Publishing the output executable failed.
    WriteOutput(FsError),
    /// Marking the published file executable (`0o755`) failed.
    #[cfg(unix)]
    Chmod { path: AString<'static>, errno: blaze_sys::Errno },
}

/// Why the local LTO cache ([`HomeLtoCache`]) stopped: its first store fault, kept and returned
/// after the LTO pass, each naming the key and the store's own error.
#[derive(Debug)]
pub(crate) enum LtoCacheFault {
    /// The record under `key` is not a code record.
    Tag { key: [u8; 32], tag: blaze_keyed::kind::Tag },
    /// The store refused the read of `key`.
    Read { key: [u8; 32], why: blaze_cas::plain::LentError },
    /// The store refused to commit the cache's arena.
    Commit { why: blaze_cas::plain::LentError },
    /// The store refused the write of `key`.
    Write { key: [u8; 32], why: blaze_cas::plain::LentError },
}

impl fmt::Display for LtoCacheFault {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            LtoCacheFault::Tag { key, tag } => write!(f, "local LTO cache key {} has unexpected tag {tag:?}", Hex(key)),
            LtoCacheFault::Read { key, why } => write!(f, "reading local LTO cache key {}: {why}", Hex(key)),
            LtoCacheFault::Commit { why } => write!(f, "committing local LTO cache arena: {why}"),
            LtoCacheFault::Write { key, why } => write!(f, "writing local LTO cache key {}: {why}", Hex(key)),
        }
    }
}

/// Why a parallel LTO LIR worker of [`CliExportLirBuilder::build_lir_batch`] built nothing more:
/// the first such fault of a batch, kept by the builder and returned by the export (the
/// `ExportLtoError` of the batch only says a row is missing).
#[derive(Debug)]
pub(crate) enum LirWorkerFault {
    /// Worker `worker` could not make its names records.
    Names { worker: usize, why: run_names::NamesInError },
    /// Worker `worker` could not reserve its epoch frame (`what`: which one).
    Frame { worker: usize, what: &'static str, why: bstd::mem::MemError },
    /// The worker task ended without its rows: it panicked or did not end in time.
    Task(bstd::task::TaskError),
    /// The proc-macro runner answer for worker `worker` was not taken within `EXPORT_HAND_WAIT`.
    ProcsAnswer { worker: usize, stopped: bstd::Stopped },
}

impl fmt::Display for LirWorkerFault {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            LirWorkerFault::Names { worker, why } => write!(f, "LTO LIR worker {worker} made no names records, so it built nothing: {why}"),
            LirWorkerFault::Frame { worker, what, why } => write!(f, "LTO LIR worker {worker} could not reserve its {what}: {why}"),
            LirWorkerFault::Task(why) => write!(f, "an LTO LIR worker ended without its rows: {why}"),
            LirWorkerFault::ProcsAnswer { worker, stopped } => write!(f, "the proc-macro runner answer for LTO LIR worker {worker} was not taken: {stopped}"),
        }
    }
}

struct Hex<'a>(&'a [u8; 32]);

impl fmt::Display for Hex<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for byte in self.0.iter() {
            write!(f, "{byte:02x}")?;
        }
        Ok(())
    }
}

impl fmt::Display for ExportCliError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ExportCliError::UnsupportedHost => write!(f, "blaze build: only arm64 macOS and arm64 Linux hosts are supported (engine_export.rs)"),
            ExportCliError::Frame => write!(f, "blaze build: could not reserve the build scratch frame (engine_export.rs)"),
            ExportCliError::Native { shown } => write!(f, "blaze build: native image: {} (engine_native.rs)", shown.as_str()),
            ExportCliError::Builder(why) => write!(f, "blaze build: code builder: {why} (engine_export.rs)"),
            ExportCliError::Roots { shown } => write!(f, "blaze build: program roots: {} (engine_export.rs)", shown.as_str()),
            ExportCliError::NotChecked { krate, function, symbol, row, reached, compiled, cached, why } => write!(
                f,
                "blaze build: reached fn {:#x} in crate `{}` (symbol {}; row {row}/{reached}, {compiled} compiled, {cached} cached) may not be built: {why} (engine_export.rs)",
                function.0,
                krate.as_str(),
                Hex(symbol)
            ),
            ExportCliError::Walk { symbol, shown } => write!(f, "blaze build: compiling symbol {}: {} (engine_export.rs)", Hex(symbol), shown.as_str()),
            ExportCliError::WorkerNames { worker, why } => write!(f, "blaze build: code worker {worker} made no names records, so it compiles nothing: {why} (engine_export.rs `run_export_worker_epoch`)"),
            ExportCliError::WorkerFrame { worker, why } => write!(f, "blaze build: code worker {worker} could not reserve its frame, so it compiles nothing: {why} (engine_export.rs `run_export_code_worker`)"),
            ExportCliError::WorkerHand { worker, row, stopped } => write!(f, "blaze build: code worker {worker}'s result for walk row {row} was not taken by the dispatcher: {stopped} (engine_export.rs `run_export_worker_epoch`)"),
            ExportCliError::LtoWorker(fault) => write!(f, "blaze build: {fault} (engine_export.rs `CliExportLirBuilder::build_lir_batch`)"),
            ExportCliError::ProcsAnswer { worker, stopped } => write!(f, "blaze build: the proc-macro runner answer for code worker {worker} was not taken: {stopped} (engine_export.rs `walk_remaining_parallel`)"),
            ExportCliError::Lto { shown } => write!(f, "blaze build: {} (engine_export.rs)", shown.as_str()),
            ExportCliError::LtoCache(fault) => write!(f, "blaze build: {fault} (engine_export.rs `HomeLtoCache`)"),
            ExportCliError::Special { what, shown } => write!(f, "blaze build: building {what}: {} (engine_export.rs)", shown.as_str()),
            ExportCliError::Store { symbol, shown } => write!(f, "blaze build: reading code entry {}: {} (engine_export.rs)", Hex(symbol), shown.as_str()),
            ExportCliError::StoreRead { symbol, why } => write!(f, "blaze build: reading the post-LTO record of {}: {why} (engine_export.rs)", Hex(symbol)),
            ExportCliError::VerifiedCache { at, why } => write!(f, "blaze build: {at} of the verified-body cache failed: {why} (engine_export.rs)"),
            ExportCliError::MissingEntry { symbol } => write!(f, "blaze build: code entry {} missing from store after step (engine_export.rs)", Hex(symbol)),
            ExportCliError::Decode { symbol, what, shown } => write!(f, "blaze build: decoding {what} {}: {} (engine_export.rs)", Hex(symbol), shown.as_str()),
            ExportCliError::Position { symbol, shown } => write!(f, "blaze build: resolving source position in {}: {} (engine_export.rs)", Hex(symbol), shown.as_str()),
            ExportCliError::Materialize { symbol, shown } => write!(f, "blaze build: materializing position-free record {}: {} (engine_export.rs)", Hex(symbol), shown.as_str()),
            ExportCliError::Export(error) => write!(f, "blaze build: {error}"),
            ExportCliError::JitManifest { shown } => write!(f, "blaze jit-exec: manifest: {} (jit_exec.rs)", shown.as_str()),
            ExportCliError::JitLauncher { shown } => write!(f, "blaze build: jit launcher: {} (engine_export.rs)", shown.as_str()),
            ExportCliError::LauncherBeside(why) => write!(f, "blaze build: jit launcher: {why} (engine_export.rs)"),
            ExportCliError::Pgo(why) => write!(f, "blaze build: {why} (pgo_store.rs)"),
            ExportCliError::KeepRoots { class, why } => write!(f, "blaze build: keeping {class} root failed: {why} (engine_export.rs)"),
            ExportCliError::KeepStore { class, why } => write!(f, "blaze build: keeping {class} in the store failed: {why} (engine_export.rs)"),
            ExportCliError::KeepCode(why) => write!(f, "blaze build: keeping program code entries failed: {why} (engine_export.rs `checkpoint_export_roots`)"),
            ExportCliError::BadOutputPath { path, why } => write!(f, "blaze build: invalid output path `{}`: {why} (engine_export.rs)", path.as_str()),
            ExportCliError::OutputHome(error) => write!(f, "blaze build: output directory: {error} (engine_export.rs)"),
            ExportCliError::OutputPath(error) => write!(f, "blaze build: output path: {error} (engine_export.rs)"),
            ExportCliError::ReadOutput(error) => write!(f, "blaze build: reading previous executable or sidecar: {error} (engine_export.rs)"),
            ExportCliError::WriteOutput(error) => write!(f, "blaze build: writing executable: {error} (engine_export.rs)"),
            #[cfg(unix)]
            ExportCliError::Chmod { path, errno } => write!(f, "blaze build: chmod 0755 `{}` failed: {errno:?} (engine_export.rs)", path.as_str()),
        }
    }
}

impl core::error::Error for ExportCliError {}

fn owned_str(text: &str, alloc: Alloc<'static>) -> AString<'static> {
    let mut s = String::new_in(alloc);
    s.push_str(text);
    s
}

fn crate_name_of_item<'a>(list: &'a blaze_world::crate_list::CrateList<'_>, item: ItemKey) -> &'a str {
    let b = item.0.to_be_bytes();
    let prefix = [b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]];
    for at in 0..blaze_world::crate_list::CrateGraph::len(list) {
        if list.key(at).prefix() == prefix {
            return blaze_world::crate_list::CrateGraph::name(list, at);
        }
    }
    "<unknown>"
}

fn crate_of_item(list: &blaze_world::crate_list::CrateList<'_>, item: ItemKey, alloc: Alloc<'static>) -> AString<'static> {
    owned_str(crate_name_of_item(list, item), alloc)
}

fn build_crate_name_map<'c, A: core::alloc::Allocator + Copy>(
    list: &'c blaze_world::crate_list::CrateList<'_>,
    alloc: A,
) -> Map<[u8; 8], &'c str, FixedState, A> {
    let n = blaze_world::crate_list::CrateGraph::len(list);
    let mut map: Map<[u8; 8], &'c str, FixedState, A> =
        Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(n) });
    for at in 0..n {
        map.entry(list.key(at).prefix())
            .or_insert_with(|| blaze_world::crate_list::CrateGraph::name(list, at));
    }
    map
}

/// Fast, zero-leak deterministic Rust symbol name formatter for one reached function instance
/// into `bump` (for Mach-O local `N_SECT` symbols). Uses an O(1) `crate_names` map, caches
/// `ItemKey -> path` across monomorphizations in `item_paths`, and resets `sym_frame` per row
/// instead of leaking `PortableTys` tables into `Maker`'s allocator.
#[expect(clippy::too_many_arguments, reason = "fast cached symbol formatting helper over maker, records, caches, scratch frame, and output bump")]
fn format_symbol_name_fast<'a, 'n, G, T, A>(
    symbol: CodeSymbol,
    tabled: ItemKey,
    instance_name: &[u8],
    maker: &Maker<'n, G, T>,
    records: &'n blaze_ladder::front2::source::Records<'n>,
    crate_names: &Map<[u8; 8], &str, FixedState, A>,
    item_paths: &mut Map<ItemKey, Option<&'a str>, FixedState, Alloc<'_>>,
    lib_paths: &mut Map<ItemKey, Option<&'a str>, FixedState, Alloc<'_>>,
    buf: &mut AString<'_>,
    sym_frame: &mut Frame,
    bump: Bump<'a>,
) -> &'a str
where
    G: blaze_ladder::body_ids::Grant,
    T: Typing<RecordsProgram<'n>>,
    A: core::alloc::Allocator + Copy,
{
    use core::fmt::Write as _;
    use blaze_ladder::front2::source::NamesSource as _;

    sym_frame.reset();
    let sym_erased = Erased::new(sym_frame);
    if let Some(formatted) = maker.format_instance_symbol(
        tabled,
        instance_name,
        item_paths,
        buf,
        sym_erased.handle(),
        bump,
    ) {
        return formatted;
    }
    let lib_path = *lib_paths.entry(tabled).or_insert_with(|| {
        let lib = records.key_beginning(tabled.0.to_be_bytes())?;
        let item = blaze_ladder::front2::item_shown::ItemShown::of_lib(records, lib);
        item.path().map(|p| &*bump.alloc_str(p))
    });
    if let Some(path) = lib_path {
        return path;
    }
    let b = tabled.0.to_be_bytes();
    let prefix = [b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]];
    let krate = crate_names.get(&prefix).copied().unwrap_or("<unknown>");
    let short = u64::from_be_bytes([
        symbol.0[0], symbol.0[1], symbol.0[2], symbol.0[3],
        symbol.0[4], symbol.0[5], symbol.0[6], symbol.0[7],
    ]);
    buf.clear();
    let _ = write!(buf, "{krate}::fn_{short:016x}");
    bump.alloc_str(buf.as_str())
}

fn owned_fmt(args: fmt::Arguments<'_>, frame: &Frame, alloc: Alloc<'static>) -> AString<'static> {
    let formatted = bstd::mem::format_in!(frame, "{args}");
    owned_str(formatted.as_str(), alloc)
}

pub(crate) fn owned_fmt_err(args: fmt::Arguments<'_>, frame: &Frame, alloc: Alloc<'static>) -> AString<'static> {
    owned_fmt(args, frame, alloc)
}

fn box_err(error: ExportCliError, heap: &'static blaze_own::Heap) -> CliError {
    CliError::Export(Box::new_in(error, heap.alloc()))
}

/// Host target platform for `blaze export`.
fn host_platform() -> Option<Platform> {
    if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
        Some(Platform::MacosArm64)
    } else if cfg!(all(target_os = "linux", target_arch = "aarch64")) {
        Some(Platform::LinuxArm64)
    } else {
        None
    }
}

/// Validates CLI flags specific to `blaze export`.
fn check_export_flags(flags: &crate::Flags<'_>) -> Result<(), CliError> {
    if flags.fix.is_some() {
        return Err(CliError::Usage("--fix is `blaze check`'s"));
    }
    if flags.each {
        return Err(CliError::Usage("--each is `blaze check`'s"));
    }
    if !flags.grants.is_empty() || !flags.raw_grants.is_empty() || !flags.grants_specs.is_empty() || !flags.program.is_empty() {
        return Err(CliError::Usage("--grant/--grants and the words after `--` are `blaze run`'s"));
    }
    if flags.status_every.is_some() {
        return Err(CliError::Usage("--status-every is `blaze check`'s"));
    }
    if flags.open == blaze_run::viewer::OpenExplore::Open {
        return Err(CliError::Usage("--open is `blaze run`'s"));
    }
    Ok(())
}

/// Target format selected by `blaze build [--target ...]`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum BuildTarget {
    Native,
}

fn parse_build_target(flag: Option<&str>) -> Result<BuildTarget, CliError> {
    match flag {
        None | Some("native") => Ok(BuildTarget::Native),
        Some(_) => Err(CliError::Usage("--target is `native`")),
    }
}

/// Build output mode selected for `blaze build`:
/// - `--jit` native build: fast JIT-on-call + persisted PGO launcher binary (no whole-program walk/LTO/link).
/// - `--aot` native build: full standalone AOT Mach-O/ELF export with LTO + persisted PGO.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum BuildMode {
    JitOnCall,
    StandaloneAot,
}

/// Sans-IO build mode selector (Rule 14): requires explicit `--jit` or `--aot`, refuses both,
/// and guides users who pass legacy `--release` alone.
fn select_build_mode(target: BuildTarget, jit: bool, aot: bool, release: bool) -> Result<BuildMode, CliError> {
    if jit && aot {
        return Err(CliError::Usage("pass either --jit or --aot, not both"));
    }
    if !jit && !aot {
        if release {
            return Err(CliError::Usage(
                "`--release` alone is deprecated on `blaze build`: pass `--aot` for a standalone optimized AOT binary (already PGO/SOTA-optimized) or `--jit` for instant JIT-on-call builds",
            ));
        }
        return Err(CliError::Usage(
            "blaze build requires either --jit (instant JIT-on-call, recommended for dev) or --aot (standalone AOT binary)",
        ));
    }
    match target {
        BuildTarget::Native if aot => Ok(BuildMode::StandaloneAot),
        BuildTarget::Native => Ok(BuildMode::JitOnCall),
    }
}

/// Reports one live progress snapshot for `blaze build`'s compiling / LTO / linking stages
/// without allocating (stack arrays only).
fn report_build_activity(
    watch: &dyn blaze_screen::Watch,
    verb: &'static str,
    bin: &str,
    progress: Option<(usize, usize)>,
    active: usize,
    hint: &'static str,
    elapsed_ms: u64,
) {
    let items = [blaze_screen::ActiveItemRef { label: bin, elapsed_ms }];
    let groups = [blaze_screen::ActiveGroupRef {
        kind: blaze_screen::WorkKind::Blaze,
        items: &items,
        extra: 0,
    }];
    let progress = progress.map(|(done, total)| {
        (
            u32::try_from(done).unwrap_or(u32::MAX),
            u32::try_from(total).unwrap_or(u32::MAX),
        )
    });
    watch.see(blaze_screen::Step::Activity(blaze_screen::Activity {
        verb,
        progress,
        active: u32::try_from(active.max(1)).unwrap_or(u32::MAX),
        hint: Some(hint),
        groups: &groups,
    }));
}

/// Top-level `blaze build` command entry point, dispatched from `main.rs`.
#[expect(clippy::too_many_arguments, reason = "top-level command entry: each argument one capability extracted at main")]
pub(crate) fn command(
    cx: &Cx,
    args: &bstd::args::Args,
    fs: &Fs,
    env: Option<&bstd::env::Env>,
    net: Option<&bstd::net::Net>,
    host: &bstd::host::Host,
    clock: &bstd::clock::Clock,
    rng: &mut bstd::rng::Rng,
    out: &Out,
    err: &Out,
    phases: &mut Phases,
    heap: &'static blaze_own::Heap,
) -> Result<Status, CliError> {
    let mut packages = Vec::new_in(cx.frame());
    let flags = crate::parse_flags(args, |name| packages.push(name))?;
    check_export_flags(&flags)?;
    let target = parse_build_target(flags.target)?;
    let mode = select_build_mode(target, flags.jit, flags.aot, flags.release)?;
    if !flags.quiet {
        crate::print_blaze_version(cx, out)?;
        if flags.aot {
            err.line(
                cx,
                "note: `--aot` compiles the full standalone binary ahead-of-time; use `--jit` for sub-second edit-run iteration",
            )?;
            if flags.release {
                err.line(
                    cx,
                    "warning: `--release` is redundant with `--aot` (`--aot` already emits PGO/SOTA-optimized standalone binaries)",
                )?;
            }
        }
    }
    let select = run_package::Select { test_packages: packages.as_slice(), ..flags.select };
    let started_ns = phases.now();
    let stats = flags.stats;
    let output_flag = flags.output;
    let view = flags.view.unwrap_or(blaze_report::frame::plain::View::Person);
    let line = crate::run_line::LineOpts::from_env(env, err, flags.color, blaze_screen::Command::Build, view, false)?;
    let line = crate::run_line::LineOpts { live: line.live && !flags.quiet, ..line };
    let profile_tag = match target {
        BuildTarget::Native if flags.aot => "aot",
        BuildTarget::Native => "jit",
    };
    let init_target_name = select.bin.or(select.package);
    let lined = crate::run_line::watched(cx, err, clock, line, |watch, bg| {
        let init_target = match init_target_name {
            Some(name) => bstd::mem::format_in!(cx.frame(), "{name} ({profile_tag})"),
            None => bstd::mem::format_in!(cx.frame(), "({profile_tag})"),
        };
        watch.see(blaze_screen::Step::Target(init_target.as_str()));
        watch.see(blaze_screen::Step::Began(blaze_screen::Stage::Checking));
        let bg_live = if line.live { Some(bg) } else { None };
        check_for_start(cx, Some(args), fs, env, net, host, rng, err, err, phases, heap, &flags, true, crate::engine_check::StartScope::Bin(select), bg_live, |standing, phases, _rng| {
            let (root, frame) = (standing.checkout, standing.frame);
            let select = run_package::Select { member: standing.member, ..select };
            let picked = match standing.picked {
                Some(picked) => picked,
                None => run_package::pick(cx, root, select, frame)?,
            };
            let picked_target = bstd::mem::format_in!(frame, "{} ({profile_tag})", picked.bin);
            watch.see(blaze_screen::Step::Target(picked_target.as_str()));
            match mode {
                BuildMode::JitOnCall => {
                    if standing.errors > 0 {
                        write_start_profile(cx, root, phases, frame)?;
                        watch.see(blaze_screen::Step::Says);
                        return Ok(standing.status);
                    }
                    let summary = build_jit_program(cx, standing, &picked, fs, host, output_flag, phases, watch)?;
                    write_start_profile(cx, root, phases, frame)?;
                    watch.see(blaze_screen::Step::Says);
                    let wall_ns = phases.since(started_ns);
                    print_jit_summary(cx, &summary, wall_ns, stats, out, err)?;
                    Ok(Status::OK)
                }
                BuildMode::StandaloneAot => {
                    let summary = export_program(cx, standing, &picked, fs, output_flag, target, started_ns, stats, phases, bg)?;
                    write_start_profile(cx, root, phases, frame)?;
                    watch.see(blaze_screen::Step::Says);
                    let wall_ns = phases.since(started_ns);
                    print_summary(cx, &summary, wall_ns, stats, out, err, frame)?;
                    Ok(Status::OK)
                }
            }
        })
    });
    lined.map_err(CliError::RunLine)?
}

/// Maximum number of entries retained in each per-worker and merged top-N compile profile table
/// (Rule 18: strictly bounded memory).
const TOP_FN_LIMIT: usize = 10;

/// Wall-clock phase durations (in nanoseconds) recorded across one `blaze build` / `blaze export`.
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
struct ExportPhaseTimes {
    front_ns: u64,
    walk_ns: u64,
    lto_ns: u64,
    link_ns: u64,
    lto_times: ExportLtoTimes,
    assemble_ns: u64,
    link_times: ExportLinkTimes,
    io_ns: u64,
}

/// Borrowed comparison key shared by [`FnCompileStat`] and [`blaze_ladder::run::make_one::MakeSizes`]
/// so fast-path rejection before allocation and bounded insertion use one ordering (Rule 30).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct FnCompileKey<'a> {
    name: &'a str,
    lower_ns: u64,
    build_ns: u64,
    emit_ns: u64,
    insts: u64,
    blocks: u64,
    frame_estimate: u64,
    entry_bytes: u64,
}

impl<'a> FnCompileKey<'a> {
    fn of_sizes(sizes: &'a blaze_ladder::run::make_one::MakeSizes) -> Self {
        Self {
            name: &sizes.function.path,
            lower_ns: u64::try_from(sizes.lower.as_nanos()).unwrap_or(u64::MAX),
            build_ns: u64::try_from(sizes.build.as_nanos()).unwrap_or(u64::MAX),
            emit_ns: u64::try_from(sizes.emit.as_nanos()).unwrap_or(u64::MAX),
            insts: sizes.insts,
            blocks: sizes.blocks,
            frame_estimate: sizes.frame_estimate,
            entry_bytes: sizes.entry_bytes,
        }
    }

    #[inline]
    const fn total_ns(&self) -> u64 {
        self.lower_ns.saturating_add(self.build_ns).saturating_add(self.emit_ns)
    }
}

/// Deterministic top-N ordering for slowest compiled functions: total compile time descending,
/// breaking ties deterministically by function name ascending then size/phase fields (Rule 25).
fn cmp_slowest_key(a: &FnCompileKey<'_>, b: &FnCompileKey<'_>) -> core::cmp::Ordering {
    b.total_ns()
        .cmp(&a.total_ns())
        .then_with(|| a.name.cmp(b.name))
        .then_with(|| b.insts.cmp(&a.insts))
        .then_with(|| b.frame_estimate.cmp(&a.frame_estimate))
        .then_with(|| b.blocks.cmp(&a.blocks))
        .then_with(|| b.entry_bytes.cmp(&a.entry_bytes))
        .then_with(|| b.lower_ns.cmp(&a.lower_ns))
        .then_with(|| b.build_ns.cmp(&a.build_ns))
        .then_with(|| b.emit_ns.cmp(&a.emit_ns))
}

/// Deterministic top-N ordering for largest compiled functions: LIR `insts` descending, then
/// `frame_estimate` descending, breaking ties deterministically by function name ascending then
/// remaining fields (Rule 25).
fn cmp_largest_key(a: &FnCompileKey<'_>, b: &FnCompileKey<'_>) -> core::cmp::Ordering {
    b.insts
        .cmp(&a.insts)
        .then_with(|| b.frame_estimate.cmp(&a.frame_estimate))
        .then_with(|| a.name.cmp(b.name))
        .then_with(|| b.blocks.cmp(&a.blocks))
        .then_with(|| b.entry_bytes.cmp(&a.entry_bytes))
        .then_with(|| b.total_ns().cmp(&a.total_ns()))
        .then_with(|| b.lower_ns.cmp(&a.lower_ns))
        .then_with(|| b.build_ns.cmp(&a.build_ns))
        .then_with(|| b.emit_ns.cmp(&a.emit_ns))
}

/// One compiled function's bounded profiling sample held in a worker or coordinator top-10 table.
#[derive(Clone, Debug, PartialEq, Eq)]
struct FnCompileStat {
    name: String<SharedAlloc<'static>>,
    lower_ns: u64,
    build_ns: u64,
    emit_ns: u64,
    insts: u64,
    blocks: u64,
    frame_estimate: u64,
    entry_bytes: u64,
}

impl FnCompileStat {
    fn from_key(key: FnCompileKey<'_>, alloc: SharedAlloc<'static>) -> Self {
        let mut name = String::with_capacity_in(key.name.len(), alloc);
        name.push_str(key.name);
        Self {
            name,
            lower_ns: key.lower_ns,
            build_ns: key.build_ns,
            emit_ns: key.emit_ns,
            insts: key.insts,
            blocks: key.blocks,
            frame_estimate: key.frame_estimate,
            entry_bytes: key.entry_bytes,
        }
    }

    fn key(&self) -> FnCompileKey<'_> {
        FnCompileKey {
            name: self.name.as_str(),
            lower_ns: self.lower_ns,
            build_ns: self.build_ns,
            emit_ns: self.emit_ns,
            insts: self.insts,
            blocks: self.blocks,
            frame_estimate: self.frame_estimate,
            entry_bytes: self.entry_bytes,
        }
    }
}

fn would_accept_key(
    list: &[FnCompileStat],
    key: &FnCompileKey<'_>,
    cmp: fn(&FnCompileKey<'_>, &FnCompileKey<'_>) -> core::cmp::Ordering,
) -> bool {
    if list.len() < TOP_FN_LIMIT {
        return true;
    }
    list.last().is_some_and(|last| cmp(key, &last.key()) == core::cmp::Ordering::Less)
}

fn insert_bounded(
    list: &mut Vec<FnCompileStat, SharedAlloc<'static>>,
    entry: FnCompileStat,
    cmp: fn(&FnCompileKey<'_>, &FnCompileKey<'_>) -> core::cmp::Ordering,
) {
    let key = entry.key();
    if !would_accept_key(list.as_slice(), &key, cmp) {
        return;
    }
    let pos = list.binary_search_by(|existing| cmp(&existing.key(), &key)).unwrap_or_else(|i| i);
    if pos >= TOP_FN_LIMIT {
        return;
    }
    if list.len() == TOP_FN_LIMIT {
        list.pop();
    }
    list.insert_shift(pos, entry);
}

/// Lock-free per-worker (and post-join merged coordinator) bounded top-10 slowest and largest
/// compiled function tables collected when `--stats` is active.
#[derive(Debug)]
struct CompileTopStats {
    slowest: Vec<FnCompileStat, SharedAlloc<'static>>,
    largest: Vec<FnCompileStat, SharedAlloc<'static>>,
    alloc: SharedAlloc<'static>,
}

impl CompileTopStats {
    fn new_in(alloc: SharedAlloc<'static>) -> Self {
        Self {
            slowest: Vec::with_capacity_in(TOP_FN_LIMIT, alloc),
            largest: Vec::with_capacity_in(TOP_FN_LIMIT, alloc),
            alloc,
        }
    }

    fn record_sizes(&mut self, sizes: &blaze_ladder::run::make_one::MakeSizes) {
        self.record_key(FnCompileKey::of_sizes(sizes));
    }

    fn record_key(&mut self, key: FnCompileKey<'_>) {
        let enter_slow = would_accept_key(self.slowest.as_slice(), &key, cmp_slowest_key);
        let enter_large = would_accept_key(self.largest.as_slice(), &key, cmp_largest_key);
        if !enter_slow && !enter_large {
            return;
        }
        let stat = FnCompileStat::from_key(key, self.alloc);
        match (enter_slow, enter_large) {
            (true, true) => {
                let dup = stat.clone();
                insert_bounded(&mut self.slowest, stat, cmp_slowest_key);
                insert_bounded(&mut self.largest, dup, cmp_largest_key);
            }
            (true, false) => insert_bounded(&mut self.slowest, stat, cmp_slowest_key),
            (false, true) => insert_bounded(&mut self.largest, stat, cmp_largest_key),
            (false, false) => {}
        }
    }

    /// Deterministically merges another worker's bounded top-10 tables into `self`.
    fn merge(&mut self, other: CompileTopStats) {
        for entry in other.slowest {
            insert_bounded(&mut self.slowest, entry, cmp_slowest_key);
        }
        for entry in other.largest {
            insert_bounded(&mut self.largest, entry, cmp_largest_key);
        }
    }
}

/// Sidecar file suffix persisted next to a Mach-O executable for incremental delta patch-linking.
const SLOTS_SIDECAR_SUFFIX: &str = ".blaze-slots";

/// Upper bound on changed functions eligible for in-place Mach-O delta patch-linking before
/// falling cleanly into a full BOLT-reordered link.
const MACHO_DELTA_MAX_CHANGED_FNS: usize = 256;

/// Explicit reason why a macOS arm64 `--release` / `--standalone` build ran a full Mach-O link
/// instead of an in-place delta patch (Rule 3).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum DeltaSkipNote {
    NoBaseline,
    CorruptSidecar(SlotTableCodecError),
    MissingSlotMeta,
    InputsChanged,
    FunctionSetChanged,
    TooManyChanged { changed: usize, total: usize },
    Refused(DeltaRefusal),
}

impl fmt::Display for DeltaSkipNote {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            DeltaSkipNote::NoBaseline => f.write_str("no prior executable or BLZSLT01 sidecar"),
            DeltaSkipNote::CorruptSidecar(err) => write!(f, "invalid BLZSLT01 sidecar: {err}"),
            DeltaSkipNote::MissingSlotMeta => f.write_str("BLZSLT01 sidecar lacks per-slot metadata"),
            DeltaSkipNote::InputsChanged => f.write_str("non-text inputs (data, imports, TLS, profile, natives, or symtab) changed"),
            DeltaSkipNote::FunctionSetChanged => f.write_str("reached function set changed"),
            DeltaSkipNote::TooManyChanged { changed, total } => {
                write!(f, "{changed}/{total} functions changed (exceeds delta threshold)")
            }
            DeltaSkipNote::Refused(refusal) => write!(f, "{refusal}"),
        }
    }
}

/// Result of attempting Mach-O delta patch-linking during one `blaze export`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum DeltaLinkReport {
    NotApplicable,
    Patched { patched_fns: usize, total_fns: usize, touched_pages: usize },
    FullLink { reason: DeltaSkipNote },
}

/// Summary metrics collected during one `blaze export`.
struct ExportSummary<'f> {
    output: &'f str,
    exported: Exported,
    data_count: usize,
    tls_count: usize,
    compiled: usize,
    cached: usize,
    edge_cache_hits: usize,
    unkeyed: usize,
    stubs: usize,
    lto_bodies: usize,
    lto_inlined: usize,
    lto_hot: usize,
    delta_report: DeltaLinkReport,
    phase_times: ExportPhaseTimes,
    shared_front_stats: SharedLazyFrontStats,
    unified_stats: crate::run_parent::UnifiedFastPathStats,
    top_stats: Option<CompileTopStats>,
}

/// How one walked row's entry bytes are held until assembly.
enum RowOutcome {
    Keyed(CodeKey),
    Unkeyed(Vec<u8, SharedAlloc<'static>>),
    /// Unkeyed lightweight `BLZLRS01` LIR-only walk stub produced during `EmitMode::LirOnly` walks
    /// (zero throwaway `TierName::Reference` machine code emitted). Stored in `SharedAlloc` so it
    /// is freed immediately when replaced by `LtoCached` or `Lto` before linking (never exhausts
    /// `export_frame`).
    LirStub {
        stub: Vec<u8, SharedAlloc<'static>>,
    },
    /// Cached or newly persisted `BLZLRS01` LIR-only walk stub stored in `HomeCodeStore` through
    /// its domain-separated [`lir_stub_ptr_key`] pointer and borrowed zero-copy via
    /// `entry_of(&codes, key)` (Rule 51).
    LirStubKeyed(CodeKey),
    /// Whole-program cross-function LTO-optimized `CodeRecord` emitted for the host CPU
    /// (`Machine::SME2 | Machine::CSSC | Machine::SHA3`), kept ephemeral in `SharedAlloc` so
    /// host-specific code never enters portable `HomeCodeStore` (Rule 25) and is freed cleanly
    /// after linking.
    Lto {
        record: Vec<u8, SharedAlloc<'static>>,
        vtable_data: Vec<(CodeSymbol, Vec<u8, SharedAlloc<'static>>), SharedAlloc<'static>>,
    },
    /// Whole-program cross-function LTO-optimized `BLZOLT01` record persisted in `Namespace::LOCAL`
    /// and read zero-copy from `lent` at assemble time (Rule 51).
    LtoCached(blaze_cas::Key),
    /// A non-root library/cold function that `blaze-build` cannot lower to LIR yet: replaced by a
    /// deterministic trap stub (`write(2, msg, len); _exit(125); brk #0`) that reports the exact
    /// refusal if ever called at runtime (same contract as `blaze-ladder/src/run.rs` `Stubs`).
    /// Stored in `SharedAlloc` so stub bytes never accumulate in `export_frame`.
    UnbuiltStub(Vec<u8, SharedAlloc<'static>>),
}

/// Domain separator for `BLZLRS01` LIR-only walk stub pointers in `HomeCodeStore` (`Namespace::LOCAL`).
/// Keeps `BLZLRS01` stubs completely disjoint from regular `TierName::Reference` `CodeKey` pointers
/// so `blaze run`, `blaze test`, and `EmitMode::Full` walks never observe a `BLZLRS01` stub, while
/// incremental `blaze build --release` hits cached stubs in O(1) without re-lowering unchanged
/// functions (Rule 21, Rule 51).
const LIR_STUB_PTR_DOMAIN: &str = "blaze build lir-only walk stub ptr 1";

#[inline]
fn lir_stub_ptr_key(key: CodeKey) -> CodeKey {
    CodeKey(blaze_ids::ContentId::of(LIR_STUB_PTR_DOMAIN, &key.0.0))
}

/// [`blaze_ladder::code_records::CodeStore`] wrapper enforcing the Rule 21 / Rule 51 store
/// isolation invariant during `EmitMode::LirOnly` walks while caching `BLZLRS01` stubs across
/// incremental `blaze build --release` invocations:
/// - Real `CodeRecord`, static, and TLS entries pass through directly under their regular `CodeKey`.
/// - `BLZLRS01` stubs are stored content-addressed under `content_key` (disjoint magic prefix
///   `BLZLRS01` vs `BZCE`/`BZST`) and pointed ONLY from [`lir_stub_ptr_key(key)`], never from `key`.
/// - When `accept_lir_stubs` is `true` (`EmitMode::LirOnly`), `pointed(key)` checks `key` first
///   (preferring any existing real `CodeRecord`), then falls back to `lir_stub_ptr_key(key)`.
/// - When `accept_lir_stubs` is `false` (`EmitMode::Full`, e.g. post-LTO extra rows), `pointed(key)`
///   never resolves `BLZLRS01` stubs.
struct LirOnlyCodeStore<'s, 'm, D: blaze_core::Driver> {
    inner: &'s mut HomeCodeStore<'m, D>,
    accept_lir_stubs: bool,
    intercepted_stub: Option<CodeKey>,
}

impl<'s, 'm, D: blaze_core::Driver> LirOnlyCodeStore<'s, 'm, D> {
    fn new(inner: &'s mut HomeCodeStore<'m, D>, accept_lir_stubs: bool) -> Self {
        Self { inner, accept_lir_stubs, intercepted_stub: None }
    }
}

impl<D: blaze_core::Driver> blaze_ladder::code_records::CodeStore for LirOnlyCodeStore<'_, '_, D> {
    fn get(&self, key: CodeKey) -> Result<Option<&[u8]>, blaze_ladder::code_records::StoreError> {
        self.inner.get(key)
    }

    fn put(
        &mut self,
        class: blaze_ladder::code_records::CodeClass,
        key: CodeKey,
        bytes: &[u8],
    ) -> Result<(), blaze_ladder::code_records::StoreError> {
        if bytes.starts_with(LIR_STUB_MAGIC) {
            self.intercepted_stub = Some(key);
        } else {
            self.intercepted_stub = None;
        }
        self.inner.put(class, key, bytes)
    }

    fn pointed(&self, key: CodeKey) -> Result<Option<CodeKey>, blaze_ladder::code_records::StoreError> {
        if let Some(target) = self.inner.pointed(key)? {
            return Ok(Some(target));
        }
        if self.accept_lir_stubs && self.inner.get(key)?.is_none() {
            return self.inner.pointed(lir_stub_ptr_key(key));
        }
        Ok(None)
    }

    fn point(
        &mut self,
        class: blaze_ladder::code_records::CodeClass,
        key: CodeKey,
        content: CodeKey,
    ) -> Result<(), blaze_ladder::code_records::StoreError> {
        if self.intercepted_stub == Some(content) {
            self.intercepted_stub = None;
            return self.inner.point(class, lir_stub_ptr_key(key), content);
        }
        self.inner.point(class, key, content)
    }
}

/// Classifies a `Stepped::Found(under)` cache hit as either a zero-copy `LirStubKeyed` (when
/// `under` holds a `BLZLRS01` walk stub) or a regular `Keyed` entry.
fn found_outcome<D: blaze_core::Driver>(
    codes: &HomeCodeStore<'_, D>,
    under: CodeKey,
) -> RowOutcome {
    if entry_of(codes, under)
        .ok()
        .flatten()
        .is_some_and(|bytes| bytes.starts_with(LIR_STUB_MAGIC))
    {
        RowOutcome::LirStubKeyed(under)
    } else {
        RowOutcome::Keyed(under)
    }
}

/// Returns `true` iff a `BLZLRS01` walk stub touches ONLY settled non-workspace (`Toolchain` /
/// `Dependency`) items across `tabled`, generic `name`, declared callees/statics/thread-locals,
/// and read-list questions (mirroring `test_cache::is_closed_verified_entry`, Rule 21).
fn is_closed_lir_stub(tabled: ItemKey, name: &[u8], entry: &[u8], ids: &crate::run_ids::RunIds<'_>) -> bool {
    use blaze_ladder::body_ids::{each_item, is_synthetic_shim_item};
    use crate::test_cache::is_closed_item;

    if !is_synthetic_shim_item(tabled) && !is_closed_item(tabled, ids) {
        return false;
    }
    let mut ok = true;
    if each_item(name, |item| {
        if ok && !is_closed_item(item, ids) {
            ok = false;
        }
    })
    .is_err()
        || !ok
    {
        return false;
    }
    let Ok(view) = LirStubView::read(entry) else {
        return false;
    };
    view.each_static(|item| {
        if ok && !is_closed_item(item, ids) {
            ok = false;
        }
    });
    if !ok {
        return false;
    }
    view.each_thread_local(|item| {
        if ok && !is_closed_item(item, ids) {
            ok = false;
        }
    });
    if !ok {
        return false;
    }
    let decl_ok = view
        .each_declared(
            |d| {
                if !is_synthetic_shim_item(d.tabled) && !is_closed_item(d.tabled, ids) {
                    ok = false;
                }
                if ok
                    && each_item(d.name, |item| {
                        if ok && !is_closed_item(item, ids) {
                            ok = false;
                        }
                    })
                    .is_err()
                {
                    ok = false;
                }
                Ok::<(), ()>(())
            },
            |_| (),
        )
        .is_ok();
    if !decl_ok || !ok {
        return false;
    }
    let drop_impl_kind = blaze_ladder::code_records::reads::ReadKind::DropImpl as u8;
    for row in view.reads() {
        let Ok((question, _)) = row else {
            return false;
        };
        let is_drop_impl = question.first().copied() == Some(drop_impl_kind);
        let Some(q_name) = question.get(9..) else {
            return false;
        };
        if each_item(q_name, |item| {
            if is_drop_impl && item == ItemKey(0) {
                return;
            }
            if ok && !is_closed_item(item, ids) {
                ok = false;
            }
        })
        .is_err()
            || !ok
        {
            return false;
        }
    }
    true
}

/// Records a verified `(key, under)` pair into `VerifiedCache`, classifying BOTH regular code
/// entries (`BZCE`/`BZST`) and `BLZLRS01` LIR-only walk stubs into `closed` vs `workspace` so
/// unchanged dependency/toolchain stubs skip read-list re-verification in O(1) across workspace
/// edits (Rule 21). Returns `true` iff the entry was classified as settled (`verified.closed`).
fn record_verified_any(
    verified: &mut crate::test_cache::VerifiedCache,
    key: CodeKey,
    under: CodeKey,
    tabled: ItemKey,
    name: &[u8],
    entry: &[u8],
    ids: &crate::run_ids::RunIds<'_>,
) -> bool {
    let pair = (key.0.0, under.0.0);
    let is_closed = if entry.starts_with(LIR_STUB_MAGIC) {
        is_closed_lir_stub(tabled, name, entry, ids)
    } else {
        crate::test_cache::is_closed_verified_entry(tabled, name, entry, ids)
    };
    let inserted = if is_closed {
        verified.closed.insert(pair)
    } else {
        verified.workspace.insert(pair)
    };
    if inserted {
        verified.dirty = true;
    }
    is_closed
}

/// Records a newly made keyed entry (regular `CodeRecord` or `BLZLRS01` stub) into `VerifiedCache`.
/// Returns `Some(true)` if classified as closed, `Some(false)` if workspace, or `None` if unkeyed.
/// Uses `row_scratch` (reset per call) so `body_ids::instance_key` never leaks into `export_frame`.
#[expect(clippy::too_many_arguments, reason = "records newly compiled entry or LIR stub into VerifiedCache")]
fn record_verified_made(
    verified: &mut crate::test_cache::VerifiedCache,
    symbol: CodeSymbol,
    tabled: ItemKey,
    name: &[u8],
    entry: &[u8],
    under: CodeKey,
    ids: &crate::run_ids::RunIds<'_>,
    builder: &blaze_ladder::code_records::Builder,
    row_scratch: &mut Frame,
) -> Option<bool> {
    reset_row_scratch(row_scratch);
    let scratch_erased = Erased::new(&*row_scratch);
    body_ids::instance_key(symbol, tabled, name, ids, builder, &builder.producer, scratch_erased.handle())
        .map(|ik| record_verified_any(verified, ik, under, tabled, name, entry, ids))
}

/// Computes the checkout-path-free CAS pointer key for a persisted `BLZCEG01` [`WalkEdgeCache`]
/// under the existing `code` domain (`EXPORT_VERIFIED_DOMAIN`) with explicit length-delimited
/// subtags (Rules 21, 51).
#[inline]
fn walk_edge_cache_ptr_key(
    build_shape: blaze_ids::ContentId,
    scope_digest: [u8; 32],
    producer_digest: [u8; 32],
    closed_only: bool,
) -> blaze_cas::Key {
    let mut h = blaze_ids::Hasher::new(EXPORT_VERIFIED_DOMAIN);
    h.part(if closed_only { b"BLZCEG01:closed:ptr" } else { b"BLZCEG01:full:ptr" });
    h.id(&build_shape);
    h.update(&scope_digest);
    h.update(&producer_digest);
    blaze_cas::Key(h.finish())
}

/// Computes the content-addressed CAS record key for canonical `BLZCEG01` bytes under
/// `EXPORT_VERIFIED_DOMAIN` (Rules 21, 51).
#[inline]
fn walk_edge_cache_rec_key(bytes: &[u8]) -> blaze_cas::Key {
    let mut h = blaze_ids::Hasher::new(EXPORT_VERIFIED_DOMAIN);
    h.part(b"BLZCEG01:rec");
    h.update(bytes);
    blaze_cas::Key(h.finish())
}

/// Returns `true` iff a completed zero-read row (static or thread-local) touches ONLY settled
/// `Toolchain`/`Dependency` items across its own `tabled` key and every declared child row.
fn is_zero_read_row_closed(walk: &Walk<'_>, row: usize, ids: &crate::run_ids::RunIds<'_>) -> bool {
    use blaze_ladder::body_ids::{each_item, is_synthetic_shim_item};
    use crate::test_cache::is_closed_item;

    let tabled = walk.tabled(row);
    if !is_synthetic_shim_item(tabled) && !is_closed_item(tabled, ids) {
        return false;
    }
    for &child_u32 in walk.declared(row) {
        let Ok(child) = usize::try_from(child_u32) else {
            return false;
        };
        let child_tabled = walk.tabled(child);
        if !is_synthetic_shim_item(child_tabled) && !is_closed_item(child_tabled, ids) {
            return false;
        }
        if walk.kind(child) == RowKind::Instance {
            let mut ok = true;
            if each_item(walk.name(child), |item| {
                if ok && !is_closed_item(item, ids) {
                    ok = false;
                }
            })
            .is_err()
                || !ok
            {
                return false;
            }
        }
    }
    true
}

/// Loads one persisted `BLZCEG01` [`WalkEdgeCache`] pointer + record from `lent`.
/// Returns `Ok(None)` ONLY on a genuine cache miss or GC-expired target; corrupt payloads or
/// store I/O errors are refused with a typed [`CliError`] (Rule 3).
#[expect(clippy::too_many_arguments, reason = "loads one BLZCEG01 pointer+record with GC root registration and typed refusal")]
fn load_one_walk_edge_cache<'a, D: blaze_core::Driver>(
    lent: &blaze_cas::plain::Lent<D, crate::store::plain_place::StoreAlloc>,
    ptr_key: blaze_cas::Key,
    dep_typed_program: &mut AVec<'_, blaze_cas::Key>,
    frame: &Frame,
    alloc: Alloc<'a>,
    heap: &'static blaze_own::Heap,
) -> Result<Option<WalkEdgeCache<'a>>, CliError> {
    let tag = blaze_keyed::kind::ReservedTag::Drive.tag();
    let rec_key = match lent.pointed(tag, &ptr_key) {
        Ok(Some(key)) => key,
        Ok(None) | Err(blaze_cas::plain::LentError::TargetGone { .. }) => return Ok(None),
        Err(why) => return Err(box_err(ExportCliError::KeepStore { class: "walk edge cache pointer", why }, heap)),
    };
    let held = lent
        .get(&rec_key)
        .map_err(|why| box_err(ExportCliError::KeepStore { class: "walk edge cache record", why }, heap))?
        .ok_or_else(|| box_err(ExportCliError::MissingEntry { symbol: rec_key.0.0 }, heap))?;
    if held.tag != tag {
        return Err(box_err(
            ExportCliError::Decode {
                symbol: rec_key.0.0,
                what: "BLZCEG01 walk edge cache",
                shown: owned_str("unexpected store tag on walk edge cache record", heap.alloc()),
            },
            heap,
        ));
    }
    let decoded = WalkEdgeCache::decode(held.bytes, alloc).map_err(|why| {
        box_err(
            ExportCliError::Decode {
                symbol: rec_key.0.0,
                what: "BLZCEG01 walk edge cache",
                shown: owned_fmt(format_args!("{why}"), frame, heap.alloc()),
            },
            heap,
        )
    })?;
    dep_typed_program.push(ptr_key);
    dep_typed_program.push(rec_key);
    Ok(Some(decoded))
}

/// Persists a non-empty canonical `BLZCEG01` [`WalkEdgeCache`] into `Namespace::LOCAL` under
/// `ptr_key` and registers both pointer and record keys for closing GC rooting (Rules 3, 21, 51).
#[expect(clippy::too_many_arguments, reason = "persists canonical BLZCEG01 edge cache record and pointer with GC root registration")]
fn save_one_walk_edge_cache<D: blaze_core::Driver>(
    lent: &blaze_cas::plain::Lent<D, crate::store::plain_place::StoreAlloc>,
    ptr_key: blaze_cas::Key,
    cache: &WalkEdgeCache<'_>,
    dep_typed_program: &mut AVec<'_, blaze_cas::Key>,
    frame: &Frame,
    heap: &'static blaze_own::Heap,
) -> Result<(), CliError> {
    if cache.is_empty() {
        return Ok(());
    }
    let encoded = cache.encode(heap.alloc()).map_err(|why| {
        box_err(
            ExportCliError::Decode {
                symbol: ptr_key.0.0,
                what: "BLZCEG01 walk edge cache encode",
                shown: owned_fmt(format_args!("{why}"), frame, heap.alloc()),
            },
            heap,
        )
    })?;
    let rec_key = walk_edge_cache_rec_key(encoded.as_slice());
    let tag = blaze_keyed::kind::ReservedTag::Drive.tag();
    let already_current = matches!(lent.pointed(tag, &ptr_key), Ok(Some(cur)) if cur == rec_key);
    if !already_current {
        if lent.uncommitted_bytes() > crate::store::plain_place::COMMIT_BYTES {
            lent.commit()
                .map_err(|why| box_err(ExportCliError::KeepStore { class: "walk edge cache commit", why }, heap))?;
        }
        lent.put(&rec_key, blaze_cas::plain::Namespace::LOCAL, tag, encoded.as_slice())
            .map_err(|why| box_err(ExportCliError::KeepStore { class: "walk edge cache put", why }, heap))?;
        lent.point(tag, &ptr_key, &rec_key)
            .map_err(|why| box_err(ExportCliError::KeepStore { class: "walk edge cache point", why }, heap))?;
    }
    dep_typed_program.push(ptr_key);
    dep_typed_program.push(rec_key);
    Ok(())
}

/// Command-scoped incremental call-graph edge cache coordinator over `BLZCEG01` ([`WalkEdgeCache`]):
/// - On a 0-edit warm rebuild (`today.certificate` matches), loads the exact-cert `BLZCEG01` table
///   so 100% of rows expand in `O(deg)` via [`Walk::begin_from_cached_edges`] with zero
///   `CodeStore::get` and zero `verify_keyed`.
/// - On a 1-line workspace edit (`today.certificate` changed, `closed_crates_digest` unchanged),
///   loads the settled non-workspace `BLZCEG01` table so all unchanged `core`/`std`/dependency rows
///   expand in `O(deg)` while workspace rows re-verify/recompile cleanly (Rule 21).
/// - Records every completed keyed row's canonical edges via [`Walk::record_edges`] and persists
///   both the exact-cert and settled-closed `BLZCEG01` records before closing store commit.
struct WalkEdgeRecorder<'a> {
    prev: WalkEdgeCache<'a>,
    prev_closed_only: bool,
    next_full: WalkEdgeCache<'a>,
    next_closed: WalkEdgeCache<'a>,
    closed_unders: Set<[u8; 32], FixedState, Alloc<'a>>,
}

impl<'a> WalkEdgeRecorder<'a> {
    #[expect(clippy::too_many_arguments, reason = "loads prior BLZCEG01 edge cache scoped by exact cert or closed crates digest")]
    fn load_in<D: blaze_core::Driver>(
        lent: &blaze_cas::plain::Lent<D, crate::store::plain_place::StoreAlloc>,
        build_shape: blaze_ids::ContentId,
        cert: [u8; 32],
        closed_crates_digest: [u8; 32],
        producer_digest: [u8; 32],
        verified: &crate::test_cache::VerifiedCache,
        dep_typed_program: &mut AVec<'_, blaze_cas::Key>,
        frame: &Frame,
        alloc: Alloc<'a>,
        heap: &'static blaze_own::Heap,
    ) -> Result<WalkEdgeRecorder<'a>, CliError> {
        let full_ptr = walk_edge_cache_ptr_key(build_shape, cert, producer_digest, false);
        let (prev, prev_closed_only) =
            if let Some(full) = load_one_walk_edge_cache(lent, full_ptr, dep_typed_program, frame, alloc, heap)? {
                (full, false)
            } else {
                let closed_ptr = walk_edge_cache_ptr_key(build_shape, closed_crates_digest, producer_digest, true);
                match load_one_walk_edge_cache(lent, closed_ptr, dep_typed_program, frame, alloc, heap)? {
                    Some(closed) => (closed, true),
                    None => (WalkEdgeCache::new_in(alloc), false),
                }
            };
        let mut closed_unders: Set<[u8; 32], FixedState, Alloc<'a>> = Set::new(SetOpts {
            hasher: FixedState,
            alloc,
            capacity: Some(verified.closed.len()),
        });
        for &(_, under) in verified.closed.iter() {
            closed_unders.insert(under);
        }
        Ok(WalkEdgeRecorder {
            prev,
            prev_closed_only,
            next_full: WalkEdgeCache::new_in(alloc),
            next_closed: WalkEdgeCache::new_in(alloc),
            closed_unders,
        })
    }

    #[expect(clippy::too_many_arguments, reason = "records one completed keyed walk row into full and closed BLZCEG01 edge caches")]
    fn record_row(
        &mut self,
        walk: &Walk<'_>,
        row: usize,
        under: CodeKey,
        was_edge_hit: bool,
        newly_closed: Option<bool>,
        ids: &crate::run_ids::RunIds<'_>,
        row_scratch: &mut Frame,
        frame: &Frame,
        heap: &'static blaze_own::Heap,
    ) -> Result<(), CliError> {
        let symbol = walk.symbol(row);
        let vtables: &[CodeSymbol] = if was_edge_hit {
            self.prev.get(symbol, under.0.0).map_or(&[], |edges| edges.vtables())
        } else {
            &[]
        };
        reset_row_scratch(row_scratch);
        {
            let scratch_erased = Erased::new(&*row_scratch);
            walk.record_edges(row, vtables, &mut self.next_full, scratch_erased.handle())
        }
        .map_err(|why| {
            box_err(
                ExportCliError::Walk {
                    symbol: symbol.0,
                    shown: owned_fmt(format_args!("walk edge cache record: {why}"), frame, heap.alloc()),
                },
                heap,
            )
        })?;
        let is_closed = match newly_closed {
            Some(true) => {
                self.closed_unders.insert(under.0.0);
                true
            }
            Some(false) => false,
            None => {
                if (was_edge_hit && self.prev_closed_only) || self.closed_unders.contains(&under.0.0) {
                    true
                } else if walk.kind(row) != RowKind::Instance && is_zero_read_row_closed(walk, row, ids) {
                    self.closed_unders.insert(under.0.0);
                    true
                } else {
                    false
                }
            }
        };
        if is_closed {
            reset_row_scratch(row_scratch);
            {
                let scratch_erased = Erased::new(&*row_scratch);
                walk.record_edges(row, vtables, &mut self.next_closed, scratch_erased.handle())
            }
            .map_err(|why| {
                box_err(
                    ExportCliError::Walk {
                        symbol: symbol.0,
                        shown: owned_fmt(format_args!("walk edge cache closed record: {why}"), frame, heap.alloc()),
                    },
                    heap,
                )
            })?;
        }
        Ok(())
    }

    #[expect(clippy::too_many_arguments, reason = "persists both full-cert and closed-crates BLZCEG01 edge caches into Namespace::LOCAL")]
    fn save_into<D: blaze_core::Driver>(
        &self,
        lent: &blaze_cas::plain::Lent<D, crate::store::plain_place::StoreAlloc>,
        build_shape: blaze_ids::ContentId,
        cert: [u8; 32],
        closed_crates_digest: [u8; 32],
        producer_digest: [u8; 32],
        dep_typed_program: &mut AVec<'_, blaze_cas::Key>,
        frame: &Frame,
        heap: &'static blaze_own::Heap,
    ) -> Result<(), CliError> {
        let full_ptr = walk_edge_cache_ptr_key(build_shape, cert, producer_digest, false);
        save_one_walk_edge_cache(lent, full_ptr, &self.next_full, dep_typed_program, frame, heap)?;
        let closed_ptr = walk_edge_cache_ptr_key(build_shape, closed_crates_digest, producer_digest, true);
        save_one_walk_edge_cache(lent, closed_ptr, &self.next_closed, dep_typed_program, frame, heap)?;
        Ok(())
    }
}

/// Maximum message length embedded in an unbuilt-function trap stub (fits in AArch64 `movz w2`).
const MAX_STUB_MSG: usize = 512;

/// Builds a canonical position-free `CodeRecord` for an unbuilt cold callee that writes `message`
/// to stderr (fd 2) and terminates with exit status 125 (`program::NOT_RUN`). All transient
/// formatting and `CodeRecord` construction live in `row_scratch` (reset before use) and the
/// exact encoded stub bytes are returned in `SharedAlloc`, touching neither `standing.frame` nor
/// `export_frame`.
fn make_unbuilt_stub_record(
    symbol: CodeSymbol,
    message: fmt::Arguments<'_>,
    row_scratch: &mut Frame,
    heap: &'static blaze_own::Heap,
) -> Result<Vec<u8, SharedAlloc<'static>>, ExportCliError> {
    reset_row_scratch(row_scratch);
    let scratch_ref: &Frame = &*row_scratch;
    let formatted = bstd::mem::format_in!(scratch_ref, "{message}");
    let msg = formatted.as_str();
    let mut msg_len = msg.len().min(MAX_STUB_MSG);
    while msg_len > 0 && !msg.is_char_boundary(msg_len) {
        msg_len -= 1;
    }
    let slice = msg.get(..msg_len).unwrap_or("");
    let scratch_erased = Erased::new(scratch_ref);
    let scratch_alloc = scratch_erased.handle();
    let mut rec = CodeRecord::new_in(scratch_alloc);
    rec.relro.extend_from_slice(slice.as_bytes());
    if !slice.ends_with('\n') {
        rec.relro.push(b'\n');
    }
    let len_u32 = u32::try_from(rec.relro.len()).unwrap_or(0);
    let mov_w2_len = 0x5280_0002u32 | ((len_u32 & 0xffff) << 5);
    let exit_imm = u32::from(program::NOT_RUN);
    let mov_w0_exit = 0x5280_0000u32 | ((exit_imm & 0xffff) << 5);
    let insts: [u32; 14] = [
        0xA9BF_7BFD, // 0:  stp x29, x30, [sp, #-16]!
        0x9100_03FD, // 4:  mov x29, sp
        0x5280_0040, // 8:  mov w0, #2 (stderr)
        0x9000_0001, // 12: adrp x1, relro
        0x9100_0021, // 16: add x1, x1, #0
        mov_w2_len,  // 20: movz w2, #len
        0x9000_0010, // 24: adrp x16, write
        0xF940_0210, // 28: ldr x16, [x16, #0]
        0xD63F_0200, // 32: blr x16
        mov_w0_exit, // 36: mov w0, #125 (NOT_RUN)
        0x9000_0010, // 40: adrp x16, _exit
        0xF940_0210, // 44: ldr x16, [x16, #0]
        0xD63F_0200, // 48: blr x16
        0xD420_0000, // 52: brk #0
    ];
    for inst in insts {
        rec.code.extend_from_slice(&inst.to_le_bytes());
    }
    let write_idx = rec.outside("write");
    let exit_idx = rec.outside("_exit");
    rec.sites.push(Site { at: 12, kind: SiteKind::Relro, target: NO_TARGET, addend: 0 });
    rec.sites.push(Site { at: 24, kind: SiteKind::Call, target: write_idx, addend: 0 });
    rec.sites.push(Site { at: 40, kind: SiteKind::Call, target: exit_idx, addend: 0 });
    let sealed = rec.seal().map_err(|why| ExportCliError::Materialize {
        symbol: symbol.0,
        shown: owned_fmt(format_args!("unbuilt stub seal: {why}"), scratch_ref, heap.alloc()),
    })?;
    let mut tmp = Vec::new_in(scratch_alloc);
    sealed.encode(&mut tmp);
    let mut out = Vec::with_capacity_in(tmp.len(), heap.shared());
    out.extend_from_slice(tmp.as_slice());
    Ok(out)
}

/// Maps `blaze_ladder::run::special::Roots` to `blaze_export::Entry`.
fn entry_of_roots(roots: &Roots<'_>) -> Entry {
    if let Some(shim) = roots.shim() {
        return Entry::LangStart { lang_start: shim.lang_start.symbol, main: shim.main.symbol };
    }
    match roots.form {
        EntryForm::Unit => Entry::RustMain { main: roots.entry },
        EntryForm::CMain | EntryForm::Comptime => Entry::CMain { main: roots.entry },
        EntryForm::Hosted => Entry::Hosted { start: roots.entry },
    }
}

/// Converts a `blaze_code::datum::DatumView` into a `blaze_export::Data`, allocating its
/// `DataWord` slice in `bump`.
fn datum_to_export<'a>(target: Target, view: &DatumView<'a>, bump: Bump<'a>, heap: &'static blaze_own::Heap) -> Result<Data<'a>, ExportCliError> {
    let place = match view.place() {
        DatumPlace::ReadOnly => DataPlace::ReadOnly,
        DatumPlace::Writable => DataPlace::Writable,
        DatumPlace::Zeroed { len } => DataPlace::Zeroed { len },
    };
    let align = u32::try_from(view.align()).map_err(|_| ExportCliError::Decode {
        symbol: target.symbol.0,
        what: "datum alignment",
        shown: owned_str("datum alignment exceeds u32", heap.alloc()),
    })?;
    let word_count = view.words();
    let mut words: Vec<DataWord, Bump<'a>> = Vec::with_capacity_in(word_count, bump);
    let mut outside: Vec<(CodeSymbol, &'a str), Bump<'a>> = Vec::new_in(bump);
    for w in 0..word_count {
        let word = view.word(w);
        let word_target = if word.target == OWN_DATUM {
            None
        } else {
            let idx = usize::try_from(word.target).map_err(|_| ExportCliError::Decode {
                symbol: target.symbol.0,
                what: "datum word target index",
                shown: owned_str("word target index exceeds usize", heap.alloc()),
            })?;
            let t = view.target(idx);
            if t.space.is_outside()
                && let Some(name) = view.name(t.symbol)
                && !outside.iter().any(|(s, _)| *s == t.symbol)
            {
                outside.push((t.symbol, name));
            }
            Some(t)
        };
        words.push(DataWord { at: word.at, target: word_target, addend: word.addend });
    }
    Ok(Data {
        target,
        bytes: view.bytes(),
        align,
        words: words.into_bump_slice(),
        outside: outside.into_bump_slice(),
        place,
    })
}

/// Materializes a `CodeView` into a position-free `CodeView`. When `view.positions() == 0`,
/// returns `view` directly with zero copies. Otherwise resolves every item-relative position row
/// against `source` and encodes a fresh canonical position-free `CodeRecord` in `bump`.
fn materialize_positionless<'a>(
    symbol: CodeSymbol,
    view: CodeView<'a>,
    mut source: impl FnMut(ItemKey, u32) -> Result<(u32, u32), blaze_ladder::seam::PositionGap>,
    frame: &Frame,
    bump: Bump<'a>,
    heap: &'static blaze_own::Heap,
) -> Result<CodeView<'a>, ExportCliError> {
    let pos_count = view.positions();
    if pos_count == 0 {
        return Ok(view);
    }
    // Keep temporary `CodeRecord` builder and staging encode buffer in `heap.alloc()` so only the
    // exact final sealed bytes enter `bump` (never leaking 3x-4x scratch into `export_frame`).
    let scratch = heap.alloc();
    let mut rec = CodeRecord::new_in(scratch);
    rec.code.extend_from_slice(view.code());
    rec.relro.extend_from_slice(view.relro());
    rec.frame = view.frame();
    rec.code_align = view.code_align();
    rec.relro_align = view.relro_align();

    let mut previous: Option<((ItemKey, u32), (u32, u32))> = None;
    for i in 0..pos_count {
        let row = view.position(i);
        let site = (ItemKey(row.item), row.site);
        let answer = match previous {
            Some((last, answer)) if last == site => answer,
            _ => {
                let answer = source(site.0, site.1).map_err(|why| ExportCliError::Position {
                    symbol: symbol.0,
                    shown: owned_fmt(format_args!("{row:?}: {why}"), frame, heap.alloc()),
                })?;
                previous = Some((site, answer));
                answer
            }
        };
        let resolved = row.field.value(answer);
        if resolved == 0 {
            return Err(ExportCliError::Position {
                symbol: symbol.0,
                shown: owned_fmt(format_args!("{row:?}: resolved to 0"), frame, heap.alloc()),
            });
        }
        let dst = match row.part {
            PositionPart::Code => rec.code.as_mut_slice(),
            PositionPart::Relro => rec.relro.as_mut_slice(),
        };
        let start = usize::try_from(row.at).map_err(|_| ExportCliError::Position {
            symbol: symbol.0,
            shown: owned_str("position offset exceeds usize", heap.alloc()),
        })?;
        let Some(end) = start.checked_add(4) else {
            return Err(ExportCliError::Position {
                symbol: symbol.0,
                shown: owned_str("position offset overflow", heap.alloc()),
            });
        };
        let Some(slot) = dst.get_mut(start..end) else {
            return Err(ExportCliError::Position {
                symbol: symbol.0,
                shown: owned_fmt(format_args!("position offset {start} out of bounds"), frame, heap.alloc()),
            });
        };
        slot.copy_from_slice(&resolved.to_le_bytes());
    }

    for i in 0..view.targets() {
        let t = view.target(i);
        if t.space.is_outside() {
            let Some(name) = view.name(t.symbol) else {
                return Err(ExportCliError::Materialize {
                    symbol: symbol.0,
                    shown: owned_fmt(format_args!("missing outside name for {}", t.symbol), frame, heap.alloc()),
                });
            };
            if t.space == Space::WeakOutside {
                rec.weak_outside(name);
            } else {
                rec.outside(name);
            }
        } else {
            rec.target(t);
        }
    }
    for i in 0..view.sites() {
        rec.sites.push(view.site(i));
    }
    for i in 0..view.words() {
        rec.words.push(view.word(i));
    }
    for i in 0..view.pads() {
        rec.pads.push(view.pad(i));
    }
    for i in 0..view.traps() {
        rec.traps.push(view.trap(i));
    }
    let sealed = rec.seal().map_err(|why| ExportCliError::Materialize {
        symbol: symbol.0,
        shown: owned_fmt(format_args!("seal: {why}"), frame, heap.alloc()),
    })?;
    let mut encoded: AVec<'_, u8> = Vec::new_in(scratch);
    sealed.encode(&mut encoded);
    let bytes: &'a [u8] = bump.alloc_slice_copy(encoded.as_slice());
    CodeView::read(bytes).map_err(|why| ExportCliError::Materialize {
        symbol: symbol.0,
        shown: owned_fmt(format_args!("read back: {why}"), frame, heap.alloc()),
    })
}

/// Decodes `datum_bytes` and appends it to `data` if `target` has not been seen yet (O(1) set
/// deduplication, fixing the quadratic `binary_search` + `insert_shift` bottleneck).
#[expect(clippy::too_many_arguments, reason = "datum deduplication helper over caller-owned vectors, hash set, and allocators")]
fn push_datum<'a>(
    data: &mut AVec<'_, Data<'a>>,
    seen_data: &mut Set<Target, FixedState, Alloc<'_>>,
    tls_count: &mut usize,
    target: Target,
    datum_bytes: &'a [u8],
    frame: &Frame,
    bump: Bump<'a>,
    heap: &'static blaze_own::Heap,
) -> Result<(), CliError> {
    if seen_data.insert(target) {
        let view = DatumView::read(datum_bytes)
            .map_err(|why| box_err(ExportCliError::Decode { symbol: target.symbol.0, what: "datum record", shown: owned_fmt(format_args!("{why}"), frame, heap.alloc()) }, heap))?;
        let datum = datum_to_export(target, &view, bump, heap).map_err(|e| box_err(e, heap))?;
        data.push(datum);
        if target.space == Space::Tls {
            *tls_count += 1;
        }
    }
    Ok(())
}

/// Minimum row count to fan out `assemble` work across parallel workers (avoids thread/frame
/// overhead on tiny hello-world binaries).
const ASSEMBLE_PAR_MIN_ROWS: usize = 256;
/// Contiguous rows claimed per work-stealing chunk during parallel `assemble`.
const ASSEMBLE_CHUNK_SIZE: usize = 64;
/// Virtual reservation for each parallel `assemble` worker's names frame (untouched pages cost
/// zero RSS, bounded per worker; Rule 18).
const ASSEMBLE_WORKER_FRAME: usize = 256 << 20;
/// Virtual reservation for each parallel `assemble` worker's per-row scratch frame (reset every
/// row, trimmed above [`ASSEMBLE_ROW_TRIM`]; Rule 18).
const ASSEMBLE_ROW_FRAME: usize = 256 << 20;
const ASSEMBLE_ROW_TRIM: usize = 8 << 20;
const ASSEMBLE_ROW_KEEP: usize = 2 << 20;

/// Pre-resolved immutable input slice for one walked row handed to parallel `assemble` workers
/// (`Copy + Send + Sync`, borrowing directly from `lent`, `codes`, and `outcomes` with zero copies).
#[derive(Clone, Copy)]
enum AssemblePayload<'a> {
    LtoCached {
        raw_lto_bytes: &'a [u8],
    },
    LtoInline {
        record: &'a [u8],
        vtable_data: &'a [(CodeSymbol, Vec<u8, SharedAlloc<'static>>)],
    },
    UnbuiltStub {
        stub_bytes: &'a [u8],
    },
    Entry {
        entry_bytes: &'a [u8],
    },
}

impl AssemblePayload<'_> {
    #[inline]
    fn byte_len(&self) -> usize {
        match self {
            AssemblePayload::LtoCached { raw_lto_bytes } => raw_lto_bytes.len(),
            AssemblePayload::LtoInline { record, vtable_data } => {
                let mut total = record.len();
                for (_, v) in vtable_data.iter() {
                    total = total.saturating_add(v.len());
                }
                total
            }
            AssemblePayload::UnbuiltStub { stub_bytes } => stub_bytes.len(),
            AssemblePayload::Entry { entry_bytes } => entry_bytes.len(),
        }
    }
}

/// Computes a deterministic Longest-Processing-Time-first (LPT) row dispatch permutation over
/// `inputs` (largest payload bytes first, tie-broken ascending by `(symbol, row_idx)`, Rule 25)
/// so straggler functions and vtable-heavy records launch at `t = 0 ms`.
fn lpt_assemble_dispatch_order<'a>(
    inputs: &[AssembleRowInput<'_>],
    alloc: Alloc<'a>,
) -> AVec<'a, usize> {
    let mut order: AVec<'a, usize> = Vec::with_capacity_in(inputs.len(), alloc);
    for idx in 0..inputs.len() {
        order.push(idx);
    }
    order.sort_unstable_by(|&a, &b| {
        let ia = inputs.get(a);
        let ib = inputs.get(b);
        match (ia, ib) {
            (Some(la), Some(lb)) => lb
                .payload
                .byte_len()
                .cmp(&la.payload.byte_len())
                .then_with(|| la.symbol.0.cmp(&lb.symbol.0))
                .then_with(|| a.cmp(&b)),
            _ => a.cmp(&b),
        }
    });
    order
}

#[derive(Clone, Copy)]
struct AssembleRowInput<'a> {
    symbol: CodeSymbol,
    tabled: ItemKey,
    kind: RowKind,
    payload: AssemblePayload<'a>,
}

/// Decoded/materialized code record produced by one `assemble` worker: zero-copy when
/// `positions() == 0`, otherwise freshly encoded canonical positionless bytes in `SharedAlloc`.
enum AssembledRecord<'a> {
    Borrowed(CodeView<'a>),
    Materialized(Vec<u8, SharedAlloc<'static>>),
}

/// Decoded datum produced by one `assemble` worker, borrowing payload bytes and outside names
/// zero-copy from the underlying store slice.
struct AssembledDatum<'a> {
    target: Target,
    bytes: &'a [u8],
    align: u32,
    words: Vec<DataWord, SharedAlloc<'static>>,
    outside: Vec<(CodeSymbol, &'a str), SharedAlloc<'static>>,
    place: DataPlace,
}

/// Per-row output from a parallel `assemble` worker, merged deterministically in ascending `0..N`
/// order on the coordinator thread (Rule 25).
struct AssembledRow<'a> {
    func: Option<(CodeSymbol, AssembledRecord<'a>, Tier)>,
    datums: Vec<AssembledDatum<'a>, SharedAlloc<'static>>,
    sym_name: Option<String<SharedAlloc<'static>>>,
}

/// `Send`-safe typed error returned from parallel `assemble` workers (Rule 3, Rule 20).
enum AssembleWorkerError {
    Frame,
    Decode { symbol: [u8; 32], what: &'static str, shown: String<SharedAlloc<'static>> },
    Position { symbol: [u8; 32], shown: String<SharedAlloc<'static>> },
    Materialize { symbol: [u8; 32], shown: String<SharedAlloc<'static>> },
    Worker(&'static str),
}

impl AssembleWorkerError {
    fn into_cli_error(self, heap: &'static blaze_own::Heap) -> CliError {
        let err = match self {
            AssembleWorkerError::Frame => ExportCliError::Frame,
            AssembleWorkerError::Decode { symbol, what, shown } => ExportCliError::Decode {
                symbol,
                what,
                shown: owned_str(shown.as_str(), heap.alloc()),
            },
            AssembleWorkerError::Position { symbol, shown } => ExportCliError::Position {
                symbol,
                shown: owned_str(shown.as_str(), heap.alloc()),
            },
            AssembleWorkerError::Materialize { symbol, shown } => ExportCliError::Materialize {
                symbol,
                shown: owned_str(shown.as_str(), heap.alloc()),
            },
            AssembleWorkerError::Worker(what) => ExportCliError::Materialize {
                symbol: [0; 32],
                shown: owned_str(what, heap.alloc()),
            },
        };
        box_err(err, heap)
    }
}

/// Decodes a `DatumView` into a `Send`-safe [`AssembledDatum`] allocated in `shared` (parallel
/// counterpart to [`datum_to_export`], producing identical `Data` fields).
fn datum_to_export_shared<'a>(
    target: Target,
    view: &DatumView<'a>,
    shared: SharedAlloc<'static>,
) -> Result<AssembledDatum<'a>, AssembleWorkerError> {
    let place = match view.place() {
        DatumPlace::ReadOnly => DataPlace::ReadOnly,
        DatumPlace::Writable => DataPlace::Writable,
        DatumPlace::Zeroed { len } => DataPlace::Zeroed { len },
    };
    let align = u32::try_from(view.align()).map_err(|_| AssembleWorkerError::Decode {
        symbol: target.symbol.0,
        what: "datum alignment",
        shown: export_err_string(format_args!("datum alignment exceeds u32"), shared),
    })?;
    let word_count = view.words();
    let mut words: Vec<DataWord, SharedAlloc<'static>> = Vec::with_capacity_in(word_count, shared);
    let mut outside: Vec<(CodeSymbol, &'a str), SharedAlloc<'static>> = Vec::new_in(shared);
    for w in 0..word_count {
        let word = view.word(w);
        let word_target = if word.target == OWN_DATUM {
            None
        } else {
            let idx = usize::try_from(word.target).map_err(|_| AssembleWorkerError::Decode {
                symbol: target.symbol.0,
                what: "datum word target index",
                shown: export_err_string(format_args!("word target index exceeds usize"), shared),
            })?;
            let t = view.target(idx);
            if t.space.is_outside()
                && let Some(name) = view.name(t.symbol)
                && !outside.iter().any(|(s, _)| *s == t.symbol)
            {
                outside.push((t.symbol, name));
            }
            Some(t)
        };
        words.push(DataWord { at: word.at, target: word_target, addend: word.addend });
    }
    Ok(AssembledDatum {
        target,
        bytes: view.bytes(),
        align,
        words,
        outside,
        place,
    })
}

/// Parallel worker counterpart to [`materialize_positionless`]: zero-copy when `view.positions() == 0`,
/// otherwise resolves item-relative source positions using `source` inside `scratch` and returns
/// the canonical sealed position-free record bytes in `shared` (bit-identical to serial).
fn materialize_positionless_shared<'a>(
    symbol: CodeSymbol,
    view: CodeView<'a>,
    mut source: impl FnMut(ItemKey, u32) -> Result<(u32, u32), blaze_ladder::seam::PositionGap>,
    scratch: Alloc<'_>,
    shared: SharedAlloc<'static>,
) -> Result<AssembledRecord<'a>, AssembleWorkerError> {
    let pos_count = view.positions();
    if pos_count == 0 {
        return Ok(AssembledRecord::Borrowed(view));
    }
    let mut rec = CodeRecord::new_in(scratch);
    rec.code.extend_from_slice(view.code());
    rec.relro.extend_from_slice(view.relro());
    rec.frame = view.frame();
    rec.code_align = view.code_align();
    rec.relro_align = view.relro_align();

    let mut previous: Option<((ItemKey, u32), (u32, u32))> = None;
    for i in 0..pos_count {
        let row = view.position(i);
        let site = (ItemKey(row.item), row.site);
        let answer = match previous {
            Some((last, answer)) if last == site => answer,
            _ => {
                let answer = source(site.0, site.1).map_err(|why| AssembleWorkerError::Position {
                    symbol: symbol.0,
                    shown: export_err_string(format_args!("{row:?}: {why}"), shared),
                })?;
                previous = Some((site, answer));
                answer
            }
        };
        let resolved = row.field.value(answer);
        if resolved == 0 {
            return Err(AssembleWorkerError::Position {
                symbol: symbol.0,
                shown: export_err_string(format_args!("{row:?}: resolved to 0"), shared),
            });
        }
        let dst = match row.part {
            PositionPart::Code => rec.code.as_mut_slice(),
            PositionPart::Relro => rec.relro.as_mut_slice(),
        };
        let start = usize::try_from(row.at).map_err(|_| AssembleWorkerError::Position {
            symbol: symbol.0,
            shown: export_err_string(format_args!("position offset exceeds usize"), shared),
        })?;
        let Some(end) = start.checked_add(4) else {
            return Err(AssembleWorkerError::Position {
                symbol: symbol.0,
                shown: export_err_string(format_args!("position offset overflow"), shared),
            });
        };
        let Some(slot) = dst.get_mut(start..end) else {
            return Err(AssembleWorkerError::Position {
                symbol: symbol.0,
                shown: export_err_string(format_args!("position offset {start} out of bounds"), shared),
            });
        };
        slot.copy_from_slice(&resolved.to_le_bytes());
    }

    for i in 0..view.targets() {
        let t = view.target(i);
        if t.space.is_outside() {
            let Some(name) = view.name(t.symbol) else {
                return Err(AssembleWorkerError::Materialize {
                    symbol: symbol.0,
                    shown: export_err_string(format_args!("missing outside name for {}", t.symbol), shared),
                });
            };
            if t.space == Space::WeakOutside {
                rec.weak_outside(name);
            } else {
                rec.outside(name);
            }
        } else {
            rec.target(t);
        }
    }
    for i in 0..view.sites() {
        rec.sites.push(view.site(i));
    }
    for i in 0..view.words() {
        rec.words.push(view.word(i));
    }
    for i in 0..view.pads() {
        rec.pads.push(view.pad(i));
    }
    for i in 0..view.traps() {
        rec.traps.push(view.trap(i));
    }
    let sealed = rec.seal().map_err(|why| AssembleWorkerError::Materialize {
        symbol: symbol.0,
        shown: export_err_string(format_args!("seal: {why}"), shared),
    })?;
    let mut encoded_tmp: AVec<'_, u8> = Vec::new_in(scratch);
    sealed.encode(&mut encoded_tmp);
    let mut encoded: Vec<u8, SharedAlloc<'static>> = Vec::with_capacity_in(encoded_tmp.len(), shared);
    encoded.extend_from_slice(encoded_tmp.as_slice());
    Ok(AssembledRecord::Materialized(encoded))
}

/// Worker-local symbol formatter used when `maker.program()` is `None` (warm incremental builds):
/// exact match to [`format_symbol_name_fast`]'s `lib_paths` + `{krate}::fn_{short:016x}` path.
fn format_symbol_name_lib_shared<'n>(
    symbol: CodeSymbol,
    tabled: ItemKey,
    records: &'n blaze_ladder::front2::source::Records<'n>,
    crate_names: &Map<[u8; 8], &str, FixedState, SharedAlloc<'static>>,
    lib_paths: &mut Map<ItemKey, Option<String<SharedAlloc<'static>>>, FixedState, SharedAlloc<'static>>,
    shared: SharedAlloc<'static>,
) -> String<SharedAlloc<'static>> {
    use core::fmt::Write as _;
    use blaze_ladder::front2::source::NamesSource as _;

    let cached = lib_paths.entry(tabled).or_insert_with(|| {
        let lib = records.key_beginning(tabled.0.to_be_bytes())?;
        let item = blaze_ladder::front2::item_shown::ItemShown::of_lib(records, lib);
        item.path().map(|p| {
            let mut s = String::with_capacity_in(p.len(), shared);
            s.push_str(p);
            s
        })
    });
    if let Some(path) = cached.as_ref() {
        let mut s = String::with_capacity_in(path.len(), shared);
        s.push_str(path.as_str());
        return s;
    }
    let b = tabled.0.to_be_bytes();
    let prefix = [b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]];
    let krate = crate_names.get(&prefix).copied().unwrap_or("<unknown>");
    let short = u64::from_be_bytes([
        symbol.0[0], symbol.0[1], symbol.0[2], symbol.0[3],
        symbol.0[4], symbol.0[5], symbol.0[6], symbol.0[7],
    ]);
    let mut s = String::with_capacity_in(krate.len() + 21, shared);
    let _ = write!(s, "{krate}::fn_{short:016x}");
    s
}

/// Decodes, materializes, and extracts datums (and optionally formats symbol names) for one
/// pre-resolved [`AssembleRowInput`] inside a parallel `assemble` worker.
#[expect(clippy::too_many_arguments, reason = "per-row parallel assemble helper over worker-owned caches and scratch allocator")]
fn assemble_one_row<'a, 'n>(
    input: &AssembleRowInput<'a>,
    format_symbol: bool,
    records: &'n blaze_ladder::front2::source::Records<'n>,
    crate_names: &Map<[u8; 8], &str, FixedState, SharedAlloc<'static>>,
    lib_paths: &mut Map<ItemKey, Option<String<SharedAlloc<'static>>>, FixedState, SharedAlloc<'static>>,
    pos_cache: &mut Map<(ItemKey, u32), (u32, u32), FixedState, SharedAlloc<'static>>,
    row_alloc: Alloc<'_>,
    shared: SharedAlloc<'static>,
) -> Result<AssembledRow<'a>, AssembleWorkerError> {
    let symbol = input.symbol;
    let sym_name = if format_symbol && input.kind == RowKind::Instance {
        Some(format_symbol_name_lib_shared(symbol, input.tabled, records, crate_names, lib_paths, shared))
    } else {
        None
    };
    let mut datums: Vec<AssembledDatum<'a>, SharedAlloc<'static>> = Vec::new_in(shared);
    let mut resolve_pos = |item: ItemKey, site: u32| -> Result<(u32, u32), blaze_ladder::seam::PositionGap> {
        if let Some(&ans) = pos_cache.get(&(item, site)) {
            return Ok(ans);
        }
        let ans = records.source_position(item, site, row_alloc)?;
        pos_cache.insert((item, site), ans);
        Ok(ans)
    };
    let decode_datum = |target: Target, datum_bytes: &'a [u8], datums: &mut Vec<AssembledDatum<'a>, SharedAlloc<'static>>| -> Result<(), AssembleWorkerError> {
        let view = DatumView::read(datum_bytes).map_err(|why| AssembleWorkerError::Decode {
            symbol: target.symbol.0,
            what: "datum record",
            shown: export_err_string(format_args!("{why}"), shared),
        })?;
        datums.push(datum_to_export_shared(target, &view, shared)?);
        Ok(())
    };

    let func = match input.payload {
        AssemblePayload::LtoCached { raw_lto_bytes } => {
            let hdr = decode_lto_scc_header(raw_lto_bytes).ok_or_else(|| AssembleWorkerError::Decode {
                symbol: symbol.0,
                what: "BLZOLT01 header",
                shown: export_err_string(format_args!("corrupt BLZOLT01 record"), shared),
            })?;
            let raw_view = CodeView::read(hdr.record).map_err(|why| AssembleWorkerError::Decode {
                symbol: symbol.0,
                what: "LTO code record",
                shown: export_err_string(format_args!("{why}"), shared),
            })?;
            let rec = materialize_positionless_shared(symbol, raw_view, &mut resolve_pos, row_alloc, shared)?;
            hdr.each_vtable(|vtable_sym, datum_bytes| {
                decode_datum(Target { space: Space::Vtable, symbol: vtable_sym }, datum_bytes, &mut datums)
            })?;
            Some((symbol, rec, Tier::Optimized))
        }
        AssemblePayload::LtoInline { record, vtable_data } => {
            let raw_view = CodeView::read(record).map_err(|why| AssembleWorkerError::Decode {
                symbol: symbol.0,
                what: "LTO code record",
                shown: export_err_string(format_args!("{why}"), shared),
            })?;
            let rec = materialize_positionless_shared(symbol, raw_view, &mut resolve_pos, row_alloc, shared)?;
            for (vtable_sym, datum_bytes) in vtable_data.iter() {
                decode_datum(Target { space: Space::Vtable, symbol: *vtable_sym }, datum_bytes.as_slice(), &mut datums)?;
            }
            Some((symbol, rec, Tier::Optimized))
        }
        AssemblePayload::UnbuiltStub { stub_bytes } => {
            let view = CodeView::read(stub_bytes).map_err(|why| AssembleWorkerError::Decode {
                symbol: symbol.0,
                what: "stub code record",
                shown: export_err_string(format_args!("{why}"), shared),
            })?;
            Some((symbol, AssembledRecord::Borrowed(view), Tier::Fast))
        }
        AssemblePayload::Entry { entry_bytes } => {
            let rec_bytes = statics::entry_record(entry_bytes).map_err(|why| AssembleWorkerError::Decode {
                symbol: symbol.0,
                what: "code entry",
                shown: export_err_string(format_args!("{why}"), shared),
            })?;
            let func_opt = match input.kind {
                RowKind::Instance => {
                    let raw_view = CodeView::read(rec_bytes).map_err(|why| AssembleWorkerError::Decode {
                        symbol: symbol.0,
                        what: "code record",
                        shown: export_err_string(format_args!("{why}"), shared),
                    })?;
                    let rec = materialize_positionless_shared(symbol, raw_view, &mut resolve_pos, row_alloc, shared)?;
                    Some((symbol, rec, Tier::Fast))
                }
                RowKind::Static => {
                    decode_datum(Target { space: Space::Static, symbol }, rec_bytes, &mut datums)?;
                    None
                }
                RowKind::ThreadLocal => {
                    decode_datum(Target { space: Space::Tls, symbol }, rec_bytes, &mut datums)?;
                    None
                }
            };
            statics::each_vtable_datum(
                entry_bytes,
                |vtable_sym, datum_bytes| {
                    decode_datum(Target { space: Space::Vtable, symbol: vtable_sym }, datum_bytes, &mut datums)
                },
                |why| AssembleWorkerError::Decode {
                    symbol: symbol.0,
                    what: "vtable entry",
                    shown: export_err_string(format_args!("{why}"), shared),
                },
            )?;
            func_opt
        }
    };
    Ok(AssembledRow { func, datums, sym_name })
}

/// Checks whether a `CodeView` references any Rust thread-local symbol (`Space::Tls`,
/// `tls_getter_symbol`, or `tls_desc_symbol`).
fn code_touches_tls(view: &CodeView<'_>, getter: CodeSymbol, descriptor: CodeSymbol) -> bool {
    for i in 0..view.targets() {
        let t = view.target(i);
        match t.space {
            Space::Tls => return true,
            Space::Func if t.symbol == getter => return true,
            Space::Static if t.symbol == descriptor => return true,
            _ => {}
        }
    }
    false
}

/// Virtual reservation for each parallel export LTO worker's reusable scratch frame (reset after
/// every body, trimmed when committed exceeds [`EXPORT_LTO_WORKER_TRIM`]). Untouched virtual pages
/// cost zero RSS; 2 GiB avoids exhausting bump space on large post-inline functions.
const EXPORT_LTO_WORKER_FRAME: usize = 2 << 30;
const EXPORT_LTO_WORKER_KEEP: usize = 4 << 20;
const EXPORT_LTO_WORKER_TRIM: usize = 32 << 20;
/// Minimum batch count to fan out export LTO work across worker threads.
const EXPORT_LTO_PAR_MIN: usize = 2;

/// Chooses the dynamic work-stealing batch size for `count` items across `worker_count` workers.
#[inline]
const fn lto_batch_size(count: usize, worker_count: usize) -> usize {
    if count >= worker_count.saturating_mul(16) { 4 } else { 1 }
}

/// Atomically claims the next `[start, end)` batch of indices from `next`, returning `None` once
/// all `count` items have been claimed.
#[inline]
fn steal_next_batch(
    next: &bstd::sync::CachePadded<core::sync::atomic::AtomicUsize>,
    batch: usize,
    count: usize,
) -> Option<(usize, usize)> {
    let start = next.fetch_add(batch, core::sync::atomic::Ordering::Relaxed);
    if start >= count {
        return None;
    }
    Some((start, start.saturating_add(batch).min(count)))
}

/// LPT-aware two-zone lock-free work stealer: claims 1 item at a time in the head `single_prefix`
/// (where Longest-Processing-Time-first ordering places the heaviest functions so no single worker
/// bundles multiple giant functions) and in the final `single_prefix` tail, and claims up to
/// `tail_batch` items across the light middle bulk. Every index in `0..count` is claimed by
/// exactly one worker.
#[inline]
fn steal_next_lpt_batch(
    next: &bstd::sync::CachePadded<core::sync::atomic::AtomicUsize>,
    single_prefix: usize,
    tail_batch: usize,
    count: usize,
) -> Option<(usize, usize)> {
    let tail_batch = tail_batch.max(1);
    loop {
        let cur = next.load(core::sync::atomic::Ordering::Relaxed);
        if cur >= count {
            return None;
        }
        let rem = count.saturating_sub(cur);
        let take = if cur < single_prefix || rem <= single_prefix {
            1
        } else {
            tail_batch.min(rem)
        };
        let end = cur.saturating_add(take).min(count);
        if next
            .compare_exchange_weak(
                cur,
                end,
                core::sync::atomic::Ordering::Relaxed,
                core::sync::atomic::Ordering::Relaxed,
            )
            .is_ok()
        {
            return Some((cur, end));
        }
    }
}

/// Validates and merges out-of-order `(index, T)` worker outputs into exact ascending `0..count`
/// order (Rule 25), refusing any worker/scope failure, out-of-bounds index, duplicate index, or
/// missing index (Rule 3).
fn collect_lto_worker_parts<T>(
    count: usize,
    parts: Vec<Result<Vec<(usize, T), SharedAlloc<'static>>, &'static str>, SharedAlloc<'static>>,
    scope_failed: bool,
    out_alloc: SharedAlloc<'static>,
) -> Result<Vec<T, SharedAlloc<'static>>, blaze_ladder::run::make_one::export_lto::ExportLtoSimplifyError> {
    use blaze_ladder::run::make_one::export_lto::ExportLtoSimplifyError;

    let mut slots: Vec<Option<T>, SharedAlloc<'static>> = Vec::with_capacity_in(count, out_alloc);
    for _ in 0..count {
        slots.push(None);
    }
    let mut err_what: Option<&'static str> = None;
    for part_res in parts {
        match part_res {
            Ok(part) => {
                for (idx, item) in part {
                    let Some(slot) = slots.get_mut(idx) else {
                        err_what.get_or_insert("export LTO worker index out of range");
                        continue;
                    };
                    if slot.is_some() {
                        err_what.get_or_insert("export LTO worker duplicated index");
                        continue;
                    }
                    *slot = Some(item);
                }
            }
            Err(what) => {
                err_what.get_or_insert(what);
            }
        }
    }
    if scope_failed {
        err_what.get_or_insert("export LTO worker scope join failed");
    }
    if let Some(what) = err_what {
        return Err(ExportLtoSimplifyError::Refused { inst: 0, what });
    }
    let mut out = Vec::with_capacity_in(count, out_alloc);
    for slot in slots {
        let Some(item) = slot else {
            return Err(ExportLtoSimplifyError::Refused { inst: 0, what: "export LTO worker missed index" });
        };
        out.push(item);
    }
    Ok(out)
}

/// `Cx::scope`-backed parallel executor for `optimize_export_all_par_cached`: dynamically steals
/// work across `workers` with one reusable bump [`Frame`] per worker and returns results in exact
/// ascending index order (Rule 25).
struct CliLtoRunner<'c> {
    cx: &'c Cx,
    workers: core::num::NonZeroU32,
}

impl blaze_ladder::run::make_one::export_lto::ExportLtoRunner for CliLtoRunner<'_> {
    fn par_map<T: Send, F>(
        &self,
        count: usize,
        out_alloc: SharedAlloc<'static>,
        f: F,
    ) -> Result<Vec<T, SharedAlloc<'static>>, blaze_ladder::run::make_one::export_lto::ExportLtoSimplifyError>
    where
        F: Fn(usize, Alloc<'_>) -> T + Sync,
    {
        use blaze_ladder::run::make_one::export_lto::ExportLtoSimplifyError;

        let mut out = Vec::with_capacity_in(count, out_alloc);
        if count == 0 {
            return Ok(out);
        }
        let active_workers = self.workers.get().min(self.cx.workers());
        if count < EXPORT_LTO_PAR_MIN || active_workers <= 1 {
            let mut scratch = Frame::with_reserve(EXPORT_LTO_WORKER_FRAME, bstd::mem::Tag::Other)
                .map_err(|_| ExportLtoSimplifyError::Refused { inst: 0, what: "export LTO scratch frame reserve failed" })?;
            for idx in 0..count {
                if self.cx.check().is_err() {
                    return Err(ExportLtoSimplifyError::Refused { inst: 0, what: "export LTO worker stopped" });
                }
                scratch.reset();
                if scratch.committed() > EXPORT_LTO_WORKER_TRIM {
                    scratch.trim(EXPORT_LTO_WORKER_KEEP);
                }
                let erased = Erased::new(&scratch);
                out.push(f(idx, erased.handle()));
            }
            return Ok(out);
        }

        let worker_count = usize::try_from(active_workers).unwrap_or(1).min(count);
        let batch = lto_batch_size(count, worker_count);
        let single_prefix = worker_count.saturating_mul(4);
        let next = bstd::sync::CachePadded::new(core::sync::atomic::AtomicUsize::new(0));
        let next_ref = &next;
        let f_ref = &f;
        let scope = self.cx.scope();
        scope.narrow_workers(self.workers, bstd::task::Class::Foreground);
        let mut handles = Vec::with_capacity_in(worker_count, out_alloc);
        let est_per_worker = (count / worker_count).saturating_add(batch);
        for _ in 0..worker_count {
            handles.push(scope.may_overlap(
                "export: LTO worker",
                4 << 20,
                move |worker_cx: &Cx| -> Result<_, core::convert::Infallible> {
                    let mut scratch = match Frame::with_reserve(EXPORT_LTO_WORKER_FRAME, bstd::mem::Tag::Other) {
                        Ok(frame) => frame,
                        Err(_) => return Ok(Err("export LTO worker scratch frame reserve failed")),
                    };
                    let mut local: Vec<(usize, T), SharedAlloc<'static>> = Vec::with_capacity_in(est_per_worker, out_alloc);
                    while let Some((start, end)) = steal_next_lpt_batch(next_ref, single_prefix, batch, count) {
                        if worker_cx.check().is_err() {
                            return Ok(Err("export LTO worker stopped"));
                        }
                        for idx in start..end {
                            scratch.reset();
                            if scratch.committed() > EXPORT_LTO_WORKER_TRIM {
                                scratch.trim(EXPORT_LTO_WORKER_KEEP);
                            }
                            let erased = Erased::new(&scratch);
                            local.push((idx, f_ref(idx, erased.handle())));
                        }
                    }
                    Ok(Ok(local))
                },
            ));
        }

        let mut parts: Vec<Result<Vec<(usize, T), SharedAlloc<'static>>, &'static str>, SharedAlloc<'static>> =
            Vec::with_capacity_in(handles.len(), out_alloc);
        for handle in handles {
            match handle.join(self.cx) {
                Ok(Ok(part)) => parts.push(Ok(part)),
                Ok(Err(what)) => parts.push(Err(what)),
                Err(_) => parts.push(Err("export LTO worker task panicked or stopped")),
            }
        }
        let scope_failed = scope.join(self.cx).is_err();
        collect_lto_worker_parts(count, parts, scope_failed, out_alloc)
    }
}

/// Lock-free live progress reporter shared across parallel `blaze_export::export_par` link workers.
struct LinkProgress<'c> {
    watch: &'c (dyn blaze_screen::Watch + Sync),
    clock: &'c bstd::clock::Clock,
    started: bstd::clock::Instant,
    platform_hint: &'static str,
    phase_idx: core::sync::atomic::AtomicUsize,
    last_emit_ms: core::sync::atomic::AtomicU64,
}

impl<'c> LinkProgress<'c> {
    fn new(
        watch: &'c (dyn blaze_screen::Watch + Sync),
        clock: &'c bstd::clock::Clock,
        started: bstd::clock::Instant,
        platform: Platform,
    ) -> Self {
        let platform_hint = match platform {
            Platform::MacosArm64 => "mach-o",
            Platform::LinuxArm64 => "elf",
        };
        Self {
            watch,
            clock,
            started,
            platform_hint,
            phase_idx: core::sync::atomic::AtomicUsize::new(0),
            last_emit_ms: core::sync::atomic::AtomicU64::new(0),
        }
    }

    fn next_phase_label(&self) -> &'static str {
        match self.phase_idx.fetch_add(1, core::sync::atomic::Ordering::Relaxed) {
            0 => "folding",
            1 => "relocs",
            2 => "text",
            _ => "codesign",
        }
    }

    fn maybe_emit(&self, label: &'static str, done: usize, total: usize, active: usize, force: bool) {
        if !self.watch.paths() {
            return;
        }
        let now_ms = u64::try_from(
            self.clock.now().since(self.started).unwrap_or_default().as_millis(),
        )
        .unwrap_or(u64::MAX);
        if force {
            self.last_emit_ms.store(now_ms, core::sync::atomic::Ordering::Release);
        } else {
            let prev = self.last_emit_ms.load(core::sync::atomic::Ordering::Relaxed);
            if now_ms < prev.saturating_add(blaze_screen::RUN_EVERY_MS) {
                return;
            }
            if self
                .last_emit_ms
                .compare_exchange(
                    prev,
                    now_ms,
                    core::sync::atomic::Ordering::AcqRel,
                    core::sync::atomic::Ordering::Relaxed,
                )
                .is_err()
            {
                return;
            }
        }
        report_build_activity(
            self.watch,
            "linking",
            label,
            Some((done, total.max(1))),
            active.max(1),
            self.platform_hint,
            now_ms,
        );
    }
}

/// `Cx::scope`-backed parallel executor and monotonic timer for `blaze_export::export_par`:
/// fans out BLAKE3 fold hashing, fused text copy + ARM64 relocation patching, Mach-O/ELF
/// `__text` segment copying, and 4 KiB page SHA-256 ad-hoc code signing across all workers
/// with zero `unsafe` and bit-for-bit deterministic output (Rule 25).
struct CliExportRunner<'c> {
    cx: &'c Cx,
    workers: core::num::NonZeroU32,
    shared: SharedAlloc<'static>,
    phases: &'c Phases,
    began: bstd::clock::Instant,
    progress: Option<LinkProgress<'c>>,
}

impl ExportRunner for CliExportRunner<'_> {
    fn for_each_chunk_mut<T: Send, F>(&self, out: &mut [T], min_chunk: usize, f: F)
    where
        F: Fn(usize, &mut [T]) + Sync,
    {
        let min_chunk = min_chunk.max(1);
        let active = usize::try_from(self.workers.get().min(self.cx.workers())).unwrap_or(1);
        let phase_label = self.progress.as_ref().map(LinkProgress::next_phase_label);
        if let (Some(prog), Some(label)) = (self.progress.as_ref(), phase_label) {
            prog.maybe_emit(label, 0, out.len(), active, true);
        }
        if active <= 1 || out.len() <= min_chunk {
            if !out.is_empty() {
                f(0, out);
            }
            if let (Some(prog), Some(label)) = (self.progress.as_ref(), phase_label) {
                prog.maybe_emit(label, out.len(), out.len(), 1, true);
            }
            return;
        }
        let max_chunks = (out.len() / min_chunk).max(1);
        let num_chunks = active.min(max_chunks);
        if num_chunks <= 1 {
            f(0, out);
            if let (Some(prog), Some(label)) = (self.progress.as_ref(), phase_label) {
                prog.maybe_emit(label, out.len(), out.len(), 1, true);
            }
            return;
        }
        let total_len = out.len();
        let done_items = core::sync::atomic::AtomicUsize::new(0);
        let done_ref = &done_items;
        let prog_ref = self.progress.as_ref();
        let chunk_len = out.len().div_ceil(num_chunks);
        let f_ref = &f;
        let scope = self.cx.scope();
        scope.narrow_workers(self.workers, bstd::task::Class::Foreground);
        let mut handles = Vec::with_capacity_in(num_chunks, self.shared);
        let mut rest = out;
        let mut start = 0usize;
        while !rest.is_empty() {
            let take = chunk_len.min(rest.len());
            let (head, tail) = rest.split_at_mut(take);
            let chunk_start = start;
            handles.push(scope.may_overlap(
                "export: link chunk worker",
                1 << 20,
                move |_worker_cx: &Cx| -> Result<(), core::convert::Infallible> {
                    f_ref(chunk_start, head);
                    let completed = done_ref
                        .fetch_add(take, core::sync::atomic::Ordering::Relaxed)
                        .saturating_add(take);
                    if let (Some(prog), Some(label)) = (prog_ref, phase_label) {
                        prog.maybe_emit(label, completed, total_len, num_chunks, false);
                    }
                    Ok(())
                },
            ));
            start = start.saturating_add(take);
            rest = tail;
        }
        for handle in handles {
            let _ = handle.join(self.cx);
        }
        let _ = scope.join(self.cx);
        if let (Some(prog), Some(label)) = (self.progress.as_ref(), phase_label) {
            prog.maybe_emit(label, total_len, total_len, num_chunks, true);
        }
    }

    fn map_splits_mut<T: Send, R: Send, F>(
        &self,
        buf: &mut [T],
        splits: &[usize],
        results: &mut [Option<R>],
        f: F,
    ) where
        F: Fn(usize, &mut [T]) -> R + Sync,
    {
        let num_parts = splits.len().saturating_sub(1);
        let active = usize::try_from(self.workers.get().min(self.cx.workers())).unwrap_or(1);
        let phase_label = self.progress.as_ref().map(LinkProgress::next_phase_label);
        if let (Some(prog), Some(label)) = (self.progress.as_ref(), phase_label) {
            prog.maybe_emit(label, 0, num_parts, active, true);
        }
        if active <= 1 || num_parts <= 1 {
            SequentialExportRunner.map_splits_mut(buf, splits, results, f);
            if let (Some(prog), Some(label)) = (self.progress.as_ref(), phase_label) {
                prog.maybe_emit(label, num_parts, num_parts, 1, true);
            }
            return;
        }
        let num_workers = active.min(num_parts);
        let done_parts = core::sync::atomic::AtomicUsize::new(0);
        let done_ref = &done_parts;
        let prog_ref = self.progress.as_ref();
        let parts_per_worker = num_parts.div_ceil(num_workers);
        let f_ref = &f;
        let scope = self.cx.scope();
        scope.narrow_workers(self.workers, bstd::task::Class::Foreground);
        let mut handles = Vec::with_capacity_in(num_workers, self.shared);
        let mut rest_buf = buf;
        let mut rest_res = results;
        let mut w_start = 0usize;
        while w_start < num_parts {
            let w_end = w_start.saturating_add(parts_per_worker).min(num_parts);
            let byte_start = splits.get(w_start).copied().unwrap_or(0);
            let byte_end = splits.get(w_end).copied().unwrap_or(byte_start);
            let byte_len = byte_end.saturating_sub(byte_start);
            let res_len = w_end.saturating_sub(w_start);
            let (buf_head, buf_tail) = rest_buf.split_at_mut(byte_len);
            let (res_head, res_tail) = rest_res.split_at_mut(res_len);
            let part_splits = &splits[w_start..=w_end];
            let base_part = w_start;
            handles.push(scope.may_overlap(
                "export: link reloc worker",
                1 << 20,
                move |_worker_cx: &Cx| -> Result<(), core::convert::Infallible> {
                    let mut cur_buf = buf_head;
                    let mut prev = part_splits.first().copied().unwrap_or(0);
                    let mut local_done = 0usize;
                    for (local_i, &end) in part_splits.iter().skip(1).enumerate() {
                        let len = end.saturating_sub(prev);
                        let (part_slice, tail) = cur_buf.split_at_mut(len);
                        let val = f_ref(base_part + local_i, part_slice);
                        if let Some(slot) = res_head.get_mut(local_i) {
                            *slot = Some(val);
                        }
                        cur_buf = tail;
                        prev = end;
                        local_done = local_done.saturating_add(1);
                        if local_done.is_multiple_of(64) {
                            let completed = done_ref
                                .fetch_add(64, core::sync::atomic::Ordering::Relaxed)
                                .saturating_add(64);
                            if let (Some(prog), Some(label)) = (prog_ref, phase_label) {
                                prog.maybe_emit(label, completed, num_parts, num_workers, false);
                            }
                        }
                    }
                    let rem = local_done % 64;
                    if rem > 0 {
                        let completed = done_ref
                            .fetch_add(rem, core::sync::atomic::Ordering::Relaxed)
                            .saturating_add(rem);
                        if let (Some(prog), Some(label)) = (prog_ref, phase_label) {
                            prog.maybe_emit(label, completed, num_parts, num_workers, false);
                        }
                    }
                    Ok(())
                },
            ));
            rest_buf = buf_tail;
            rest_res = res_tail;
            w_start = w_end;
        }
        for handle in handles {
            let _ = handle.join(self.cx);
        }
        let _ = scope.join(self.cx);
        if let (Some(prog), Some(label)) = (self.progress.as_ref(), phase_label) {
            prog.maybe_emit(label, num_parts, num_parts, num_workers, true);
        }
    }

    fn now_ns(&self) -> u64 {
        self.phases.since(self.began)
    }
}

/// Lock-free live progress sink for whole-program all-crate ThinLTO + SOTA host-ISA emission:
/// tracks active functions across all parallel LTO workers via `ActiveWorkerSlots` and emits
/// 50ms-throttled `Step::Activity` frames (`lto`, `(done, total)`, top-3 slowest active functions)
/// so `--release` builds never freeze at `0/N` during LTO/emit (Rule 16).
struct CliLtoProgress<'a> {
    watch: &'a (dyn blaze_screen::Watch + Sync),
    clock: &'a bstd::clock::Clock,
    started: bstd::clock::Instant,
    bin: &'a str,
    row_labels: Vec<crate::engine_status::Label, SharedAlloc<'static>>,
    slots: crate::parallel_walk::ActiveWorkerSlots,
    slot_busy: Vec<bstd::sync::CachePadded<core::sync::atomic::AtomicBool>, SharedAlloc<'static>>,
    slot_cursor: core::sync::atomic::AtomicUsize,
    total: core::sync::atomic::AtomicUsize,
    completed: core::sync::atomic::AtomicUsize,
    last_emit_ms: core::sync::atomic::AtomicU64,
}

impl<'a> CliLtoProgress<'a> {
    #[expect(clippy::too_many_arguments, reason = "pre-formats row labels once when live TUI is active so LTO workers never touch non-Sync Records")]
    fn new<'n>(
        watch: &'a (dyn blaze_screen::Watch + Sync),
        clock: &'a bstd::clock::Clock,
        started: bstd::clock::Instant,
        bin: &'a str,
        walk: &Walk<'_>,
        records: &'n blaze_ladder::front2::source::Records<'n>,
        workers: usize,
        shared: SharedAlloc<'static>,
    ) -> Self {
        let enabled = watch.paths();
        let slot_cap = if enabled {
            workers.clamp(1, crate::parallel_walk::MAX_WORKERS)
        } else {
            0
        };
        let mut slot_busy = Vec::with_capacity_in(slot_cap, shared);
        for _ in 0..slot_cap {
            slot_busy.push(bstd::sync::CachePadded::new(core::sync::atomic::AtomicBool::new(false)));
        }
        let mut row_labels = Vec::with_capacity_in(if enabled { walk.len() } else { 0 }, shared);
        if enabled {
            for row in 0..walk.len() {
                let mut lbl = crate::engine_status::Label::EMPTY;
                crate::parallel_walk::format_item_short_label(records, walk.tabled(row), 48, &mut lbl);
                row_labels.push(lbl);
            }
        }
        Self {
            watch,
            clock,
            started,
            bin,
            row_labels,
            slots: crate::parallel_walk::ActiveWorkerSlots::new_in(slot_cap, enabled, shared),
            slot_busy,
            slot_cursor: core::sync::atomic::AtomicUsize::new(0),
            total: core::sync::atomic::AtomicUsize::new(0),
            completed: core::sync::atomic::AtomicUsize::new(0),
            last_emit_ms: core::sync::atomic::AtomicU64::new(0),
        }
    }

    fn now_ms(&self) -> u64 {
        u64::try_from(
            self.clock.now().since(self.started).unwrap_or_default().as_millis(),
        )
        .unwrap_or(u64::MAX)
    }

    fn maybe_emit(&self, force: bool) {
        if !self.watch.paths() {
            return;
        }
        let now_ms = self.now_ms();
        if force {
            self.last_emit_ms.store(now_ms, core::sync::atomic::Ordering::Release);
        } else {
            let prev = self.last_emit_ms.load(core::sync::atomic::Ordering::Relaxed);
            if now_ms < prev.saturating_add(blaze_screen::RUN_EVERY_MS) {
                return;
            }
            if self
                .last_emit_ms
                .compare_exchange(
                    prev,
                    now_ms,
                    core::sync::atomic::Ordering::AcqRel,
                    core::sync::atomic::Ordering::Relaxed,
                )
                .is_err()
            {
                return;
            }
        }
        let total = self.total.load(core::sync::atomic::Ordering::Relaxed);
        let done = self.completed.load(core::sync::atomic::Ordering::Relaxed).min(total);
        let (top, active_slots) = self.slots.sample_top(now_ms);
        let mut item_refs = [blaze_screen::ActiveItemRef { label: "", elapsed_ms: 0 }; blaze_screen::MAX_GROUP_ITEMS];
        let mut count = 0usize;
        for entry in top {
            let Some((row, elapsed_ms)) = entry else {
                continue;
            };
            let label = self
                .row_labels
                .get(row)
                .map(crate::engine_status::Label::as_str)
                .filter(|s| !s.is_empty())
                .unwrap_or(self.bin);
            if let Some(dst) = item_refs.get_mut(count) {
                *dst = blaze_screen::ActiveItemRef { label, elapsed_ms };
                count += 1;
            }
        }
        let progress = Some((
            u32::try_from(done).unwrap_or(u32::MAX),
            u32::try_from(total).unwrap_or(u32::MAX),
        ));
        let active_u32 = u32::try_from(active_slots.max(1)).unwrap_or(u32::MAX);
        if count == 0 {
            let items = [blaze_screen::ActiveItemRef { label: self.bin, elapsed_ms: now_ms }];
            let groups = [blaze_screen::ActiveGroupRef {
                kind: blaze_screen::WorkKind::Blaze,
                items: &items,
                extra: 0,
            }];
            self.watch.see(blaze_screen::Step::Activity(blaze_screen::Activity {
                verb: "lto",
                progress,
                active: active_u32,
                hint: Some("thin-lto"),
                groups: &groups,
            }));
        } else {
            let extra = u16::try_from(active_slots.saturating_sub(count)).unwrap_or(u16::MAX);
            let groups = [blaze_screen::ActiveGroupRef {
                kind: blaze_screen::WorkKind::Blaze,
                items: item_refs.get(..count).unwrap_or(&[]),
                extra,
            }];
            self.watch.see(blaze_screen::Step::Activity(blaze_screen::Activity {
                verb: "lto",
                progress,
                active: active_u32,
                hint: Some("thin-lto"),
                groups: &groups,
            }));
        }
    }
}

impl LtoProgressSink for CliLtoProgress<'_> {
    fn set_total(&self, total: usize) {
        self.total.store(total, core::sync::atomic::Ordering::Relaxed);
        self.maybe_emit(true);
    }

    fn add_completed(&self, delta: usize) {
        if delta > 0 {
            self.completed.fetch_add(delta, core::sync::atomic::Ordering::Relaxed);
            self.maybe_emit(false);
        }
    }

    fn begin_row(&self, row: usize) -> Option<usize> {
        if !self.slots.is_enabled() || self.slot_busy.is_empty() {
            return None;
        }
        let cap = self.slot_busy.len();
        let start = self.slot_cursor.fetch_add(1, core::sync::atomic::Ordering::Relaxed) % cap;
        let mut chosen = None;
        for probe in 0..cap {
            let idx = (start + probe) % cap;
            if let Some(flag) = self.slot_busy.get(idx)
                && !flag.swap(true, core::sync::atomic::Ordering::AcqRel)
            {
                chosen = Some(idx);
                break;
            }
        }
        if let Some(slot) = chosen {
            self.slots.begin(slot, row, self.now_ms());
            self.maybe_emit(false);
        }
        chosen
    }

    fn end_row(&self, slot: Option<usize>, completed: bool) {
        if let Some(slot) = slot
            && slot < self.slot_busy.len()
        {
            self.slots.end(slot);
            if let Some(flag) = self.slot_busy.get(slot) {
                flag.store(false, core::sync::atomic::Ordering::Release);
            }
        }
        if completed {
            self.completed.fetch_add(1, core::sync::atomic::Ordering::Relaxed);
        }
        self.maybe_emit(false);
    }
}

/// Content-addressed local LTO cache over the command's plain store (`Namespace::LOCAL`,
/// `ReservedTag::Code`), keeping pre-LTO [`BuiltLir`] and post-LTO emitted host-ISA bodies
/// across incremental `blaze build` invocations and tracking every read/written key so
/// `checkpoint_export_roots` roots them against GC (Rule 21, Rule 51).
struct HomeLtoCache<'m, 'w, 'o, 'i, 'p, 'f, 's, 'r, 'g, D: blaze_core::Driver> {
    lent: &'m blaze_cas::plain::Lent<D, crate::store::plain_place::StoreAlloc>,
    walk: &'w Walk<'w>,
    outcomes: &'o [RowOutcome],
    ids: &'i crate::run_ids::RunIds<'i>,
    producer_digest: [u8; 32],
    phases: &'p Phases,
    began: bstd::clock::Instant,
    frame: &'f Frame,
    heap: &'static blaze_own::Heap,
    in_mem_lir: Option<&'s InMemLirSlab>,
    row_lir_keys: &'r [Option<[u8; 32]>],
    progress: Option<&'g CliLtoProgress<'g>>,
    touched_program: core::cell::RefCell<blaze_own::Vec<blaze_cas::Key, crate::store::plain_place::StoreAlloc>>,
    touched_toolchain: core::cell::RefCell<blaze_own::Vec<blaze_cas::Key, crate::store::plain_place::StoreAlloc>>,
    io_error: core::cell::RefCell<Option<LtoCacheFault>>,
}

impl<'m, 'w, 'o, 'i, 'p, 'f, 's, 'r, 'g, D: blaze_core::Driver>
    HomeLtoCache<'m, 'w, 'o, 'i, 'p, 'f, 's, 'r, 'g, D>
{
    #[expect(clippy::too_many_arguments, reason = "local LTO cache borrows store, walk, outcomes, ids, in-memory LIR slab, precomputed keys, progress sink, producer digest, clock, and allocators")]
    fn new(
        lent: &'m blaze_cas::plain::Lent<D, crate::store::plain_place::StoreAlloc>,
        walk: &'w Walk<'w>,
        outcomes: &'o [RowOutcome],
        ids: &'i crate::run_ids::RunIds<'i>,
        producer_digest: [u8; 32],
        phases: &'p Phases,
        began: bstd::clock::Instant,
        frame: &'f Frame,
        heap: &'static blaze_own::Heap,
        in_mem_lir: Option<&'s InMemLirSlab>,
        row_lir_keys: &'r [Option<[u8; 32]>],
        progress: Option<&'g CliLtoProgress<'g>>,
    ) -> Self {
        Self {
            lent,
            walk,
            outcomes,
            ids,
            producer_digest,
            phases,
            began,
            frame,
            heap,
            in_mem_lir,
            row_lir_keys,
            progress,
            touched_program: core::cell::RefCell::new(blaze_own::Vec::new_in(*lent.alloc())),
            touched_toolchain: core::cell::RefCell::new(blaze_own::Vec::new_in(*lent.alloc())),
            io_error: core::cell::RefCell::new(None),
        }
    }

    fn take_error(&self) -> Option<LtoCacheFault> {
        self.io_error.borrow_mut().take()
    }

    /// Keeps `fault` as the cache's fault unless one is already kept: the first fault is the one
    /// the export returns ([`HomeLtoCache::take_error`]); a later one is given to `ignored`.
    /// Every caller tests `io_error` first, so a second fault means two faults raced in one call.
    fn keep_fault(&self, fault: LtoCacheFault) {
        let mut slot = self.io_error.borrow_mut();
        match slot.replace(fault) {
            None => {}
            Some(first) => {
                if let Some(later) = slot.replace(first) {
                    bstd::error::ignored(later, Ignore::AfterFirstFault);
                }
            }
        }
    }

    fn into_touched_keys(
        self,
    ) -> (
        blaze_own::Vec<blaze_cas::Key, crate::store::plain_place::StoreAlloc>,
        blaze_own::Vec<blaze_cas::Key, crate::store::plain_place::StoreAlloc>,
    ) {
        (self.touched_program.into_inner(), self.touched_toolchain.into_inner())
    }

    fn record_touched(&self, is_toolchain: bool, cas_key: blaze_cas::Key) {
        if is_toolchain {
            self.touched_toolchain.borrow_mut().push(cas_key);
        } else {
            self.touched_program.borrow_mut().push(cas_key);
        }
    }
}

impl<D: blaze_core::Driver> ExportLtoCache for HomeLtoCache<'_, '_, '_, '_, '_, '_, '_, '_, '_, D> {
    fn lir_key(&self, row: usize, machine: ExportLtoMachine) -> Option<[u8; 32]> {
        if let Some(Some(precomputed)) = self.row_lir_keys.get(row).copied() {
            return Some(precomputed);
        }
        let content_key = match *self.outcomes.get(row)? {
            RowOutcome::Keyed(key) | RowOutcome::LirStubKeyed(key) => key,
            _ => return None,
        };
        let tabled = self.walk.tabled(row);
        let body = self.ids.body_check(tabled)?;
        if body.reads.is_empty() {
            return None;
        }
        Some(built_lir_cache_key(
            self.producer_digest,
            machine,
            self.walk.symbol(row),
            content_key.0.0,
            body.key.0,
            body.reads,
        ))
    }

    fn producer_digest(&self) -> Option<[u8; 32]> {
        Some(self.producer_digest)
    }

    fn get(&self, key: [u8; 32], alloc: SharedAlloc<'static>) -> Option<Vec<u8, SharedAlloc<'static>>> {
        if self.io_error.borrow().is_some() {
            return None;
        }
        if let Some(bytes) = self.in_mem_lir.and_then(|slab| slab.get(&key)) {
            let mut out: Vec<u8, SharedAlloc<'static>> = Vec::with_capacity_in(bytes.len(), alloc);
            out.extend_from_slice(bytes);
            return Some(out);
        }
        let cas_key = blaze_cas::Key(blaze_ids::ContentId(key));
        match self.lent.get(&cas_key) {
            Ok(Some(rec)) => {
                if !blaze_keyed::kind::ReservedTag::Code.is(rec.tag) {
                    self.keep_fault(LtoCacheFault::Tag { key, tag: rec.tag });
                    return None;
                }
                self.touched_program.borrow_mut().push(cas_key);
                let mut out: Vec<u8, SharedAlloc<'static>> = Vec::with_capacity_in(rec.bytes.len(), alloc);
                out.extend_from_slice(rec.bytes);
                Some(out)
            }
            Ok(None) => None,
            Err(why) => {
                self.keep_fault(LtoCacheFault::Read { key, why });
                None
            }
        }
    }

    fn get_slice_with(&self, key: [u8; 32], on_hit: &mut dyn FnMut(&[u8])) -> Option<bool> {
        if self.io_error.borrow().is_some() {
            return Some(false);
        }
        if let Some(bytes) = self.in_mem_lir.and_then(|slab| slab.get(&key)) {
            on_hit(bytes);
            return Some(true);
        }
        let cas_key = blaze_cas::Key(blaze_ids::ContentId(key));
        match self.lent.get(&cas_key) {
            Ok(Some(rec)) => {
                if !blaze_keyed::kind::ReservedTag::Code.is(rec.tag) {
                    self.keep_fault(LtoCacheFault::Tag { key, tag: rec.tag });
                    return Some(false);
                }
                on_hit(rec.bytes);
                Some(true)
            }
            Ok(None) => Some(false),
            Err(why) => {
                self.keep_fault(LtoCacheFault::Read { key, why });
                Some(false)
            }
        }
    }

    fn put(&self, key: [u8; 32], bytes: &[u8]) {
        self.put_with_class(false, key, bytes);
    }

    fn put_with_class(&self, is_toolchain: bool, key: [u8; 32], bytes: &[u8]) {
        if self.io_error.borrow().is_some() {
            return;
        }
        let cas_key = blaze_cas::Key(blaze_ids::ContentId(key));
        if self.lent.uncommitted_bytes() > crate::store::plain_place::COMMIT_BYTES
            && let Err(why) = self.lent.commit()
        {
            self.keep_fault(LtoCacheFault::Commit { why });
            return;
        }
        let ns = if is_toolchain && crate::store::TRUSTED_BUILDER {
            blaze_cas::plain::Namespace::PUBLIC
        } else {
            blaze_cas::plain::Namespace::LOCAL
        };
        match self.lent.put(
            &cas_key,
            ns,
            blaze_keyed::kind::ReservedTag::Code.tag(),
            bytes,
        ) {
            Ok(_) => {
                self.record_touched(is_toolchain, cas_key);
            }
            Err(why) => {
                self.keep_fault(LtoCacheFault::Write { key, why });
            }
        }
    }

    fn touch_with_class(&self, is_toolchain: bool, key: [u8; 32]) {
        self.record_touched(is_toolchain, blaze_cas::Key(blaze_ids::ContentId(key)));
    }

    fn progress_sink(&self) -> Option<&dyn LtoProgressSink> {
        self.progress.map(|p| p as &dyn LtoProgressSink)
    }

    fn now_ns(&self) -> u64 {
        self.phases.since(self.began)
    }
}

/// Probes `shared_front` non-blockingly for a cached `BZFZ`/`BZHV` frozen head containing an
/// extended `BZHV` [`HeadView`] for `item` (never holding a singleflight claim on miss).
fn probe_shared_extended_head<'n>(
    shared_front: &SharedLazyFrontHandle,
    records: &'n blaze_ladder::front2::source::Records<'n>,
    item: ItemKey,
) -> Option<blaze_ladder::front2::program::lazy::shared::SharedBytes> {
    use blaze_ladder::front2::heads::Want;
    use blaze_ladder::front2::program::lazy::shared::SingleflightClaim;
    use blaze_ladder::front2::tables::head::want_bytes;

    let lib = records.key_beginning(item.0.to_be_bytes())?;
    for want in [Want::Fn(lib), Want::Adt(lib), Want::Head(lib)] {
        let key = want_bytes(want);
        if !shared_front.contains_head(&key) {
            continue;
        }
        match shared_front.claim_or_wait_head(&key, core::time::Duration::ZERO) {
            SingleflightClaim::Hit(bytes) | SingleflightClaim::WaitedHit(bytes) => {
                if crate::run_parent::open_extended_head_from_bzfz(bytes.as_slice(), item).is_some() {
                    return Some(bytes);
                }
            }
            SingleflightClaim::Claimed => {
                shared_front.abandon_head_claim(&key);
            }
            SingleflightClaim::TimedOut => {}
        }
    }
    None
}

/// Attempts the Pillar #1 `UnifiedCatalog` / `MonoWorker` (`BZIR01`) fast path for one export LTO
/// row, building a verified `BuiltLir` directly from zero-copy mmap'd `BZIR01` bytes (or the
/// same-build [`DepBodyIrPool`], prepared for `machine`) with zero `LazyProgram` / `Maker`
/// involvement.
#[expect(clippy::too_many_arguments, reason = "Pillar #1 unified LTO LIR fast path borrows snapshot, dep BZIR01 pool, catalog sources, reusable frames, and stats")]
fn try_build_unified_lir_for_row<'n>(
    sync_typed: crate::engine_body_record::SyncTypedFrom<'_>,
    snapshot: &crate::store::StoreSnapshot,
    dep_bzir_pool: Option<&DepBodyIrPool>,
    shared_front: &SharedLazyFrontHandle,
    records: &'n blaze_ladder::front2::source::Records<'n>,
    settings: blaze_ladder::code_records::Settings,
    machine: ExportLtoMachine,
    fn_frame: &mut Option<Frame>,
    scratch_frame: &mut Option<Frame>,
    tabled: ItemKey,
    name: &[u8],
    shared: SharedAlloc<'static>,
    stats: &mut crate::run_parent::UnifiedFastPathStats,
) -> Option<blaze_ladder::run::make_one::BuiltLir<SharedAlloc<'static>>> {
    let pooled_ir = dep_bzir_pool.and_then(|pool| pool.get(tabled));
    let ir = if let Some(found) = crate::run_parent::lookup_verified_unified(
        sync_typed.ids,
        sync_typed.records,
        tabled,
        |key| snapshot.get(key).ok().flatten(),
    ) {
        found
    } else if let Some(arc) = pooled_ir.as_ref()
        && let Ok(opened) = blaze_body::unified::open(arc.as_slice())
        && opened.owner() == tabled
    {
        opened
    } else {
        stats.record_fallback();
        return None;
    };
    let Ok(cat_frame) = Frame::with_reserve(1 << 20, bstd::mem::Tag::Other) else {
        stats.record_fallback();
        return None;
    };
    let cat_erased = Erased::new(&cat_frame);
    let cat_alloc = cat_erased.handle();
    let mut head_keys: AVec<'_, ItemKey> = Vec::new_in(cat_alloc);
    crate::run_parent::collect_unified_head_keys(ir, &mut head_keys);

    let mut owned_heads: AVec<'_, (ItemKey, blaze_ladder::front2::program::lazy::shared::SharedBytes)> =
        Vec::new_in(cat_alloc);
    let mut cat_builder = blaze_ladder::unified::UnifiedCatalogBuilder::new_in(cat_alloc);
    cat_builder.add_verified_body(ir);
    for &hk in head_keys.iter() {
        if let Some(head) = crate::run_parent::probe_cas_extended_head(sync_typed.ids, sync_typed.records, hk, |key| {
            snapshot.get(key).ok().flatten()
        }) {
            cat_builder.add_head_view(hk, head);
        } else if let Some(shared_bytes) = probe_shared_extended_head(shared_front, records, hk) {
            owned_heads.push((hk, shared_bytes));
        }
    }
    for (hk, bytes) in owned_heads.iter() {
        if let Some(head) = crate::run_parent::open_extended_head_from_bzfz(bytes.as_slice(), *hk) {
            cat_builder.add_head_view(*hk, head);
        }
    }
    let Ok(catalog) = cat_builder.build() else {
        stats.record_fallback();
        return None;
    };
    let uf = match fn_frame.as_mut() {
        Some(f) => f,
        None => {
            let Ok(f) = Frame::with_reserve(16 << 20, bstd::mem::Tag::Other) else {
                stats.record_fallback();
                return None;
            };
            fn_frame.insert(f)
        }
    };
    let mut built = crate::run_parent::try_lower_unified_built_lir(
        &catalog,
        settings,
        uf,
        tabled,
        name,
        shared,
        stats,
    )?;
    let sf = match scratch_frame.as_mut() {
        Some(f) => f,
        None => {
            let Ok(f) = Frame::with_reserve(4 << 20, bstd::mem::Tag::Other) else {
                return Some(built);
            };
            scratch_frame.insert(f)
        }
    };
    sf.reset();
    let sc_erased = Erased::new(&*sf);
    let _ = blaze_ladder::run::make_one::export_lto::prepare_built_lir_in_place(
        &mut built,
        machine,
        sc_erased.handle(),
    );
    Some(built)
}

/// Parallel epoch-resetting batch `BuiltLir` builder for whole-program export LTO (used when
/// `HomeCodeStore` hit during `walk` but `BLZLIR02` missed in `Namespace::LOCAL`).
struct CliExportLirBuilder<'c, 'f, 'p, 'n, 'w, 'i, 'b> {
    cx: &'c Cx,
    clock: &'c bstd::clock::Clock,
    root: &'c bstd::fs::Dir<bstd::fs::ReadWrite>,
    crates: run_names::RunCrates<'f>,
    sync_typed: crate::engine_body_record::SyncTypedFrom<'f>,
    dep_bzir_pool: &'c DepBodyIrPool,
    shared_front: &'c SharedLazyFrontHandle,
    records: &'n blaze_ladder::front2::source::Records<'n>,
    procs: &'c dyn crate::job_texts::ProcsByNeed<'p>,
    ids: &'i crate::run_ids::RunIds<'i>,
    builder: &'b blaze_ladder::code_records::Builder,
    maker_entry: Option<ItemKey>,
    maker_start: blaze_ladder::run::special::MakerStart,
    worker_count: usize,
    walk: &'w Walk<'w>,
    maker: &'c mut Maker<'n, crate::run_ids::Runnable, SharedTyping<crate::engine_body_record::StoreTyped<'n>>>,
    unified_stats: crate::run_parent::UnifiedFastPathStats,
    heap: &'static blaze_own::Heap,
    /// The first parallel worker fault of a batch, which `ExportLtoError` cannot hold: taken by
    /// the export after the LTO pass and returned as `ExportCliError::LtoWorker`.
    worker_fault: Option<LirWorkerFault>,
}

/// Hands a proc-macro runner `answer` to the worker waiting on `ch`, by `by`'s deadline: `Err`
/// with the stop when the wait ended first (the worker's own wait then ends, so it builds nothing
/// more and the caller fails the export). A stop by the command's cancellation is no fault: every
/// wait of the command ends on it.
fn hand_procs_answer(
    ch: &bstd::sync::chan::OwnedChan<ExportProcsAnswer, SharedAlloc<'static>>,
    by: &Cx,
    answer: ExportProcsAnswer,
) -> Result<(), bstd::Stopped> {
    match ch.send(by, answer) {
        Ok(()) => Ok(()),
        Err(bstd::sync::chan::SendError::Stopped { value, stopped: stopped @ bstd::Stopped::Cancelled { .. } }) => {
            bstd::error::ignored(value, Ignore::CommandStopped);
            bstd::error::ignored(stopped, Ignore::CommandStopped);
            Ok(())
        }
        Err(bstd::sync::chan::SendError::Stopped { value, stopped }) => {
            bstd::error::ignored(value, Ignore::ProcsAnswerNotTaken);
            Err(stopped)
        }
        Err(bstd::sync::chan::SendError::Closed(closed)) => {
            bstd::error::ignored(closed, Ignore::ProcsAnswerNotTaken);
            unreachable!("INVARIANT: a proc-macro answer channel is closed only by its server after it stops serving (engine_export.rs)")
        }
        Err(bstd::sync::chan::SendError::Full { .. }) => unreachable!("INVARIANT: `send` waits for room; only `try_send` is refused as full (bstd chan.rs)"),
    }
}

impl ExportLirBuilder for CliExportLirBuilder<'_, '_, '_, '_, '_, '_, '_> {
    fn build_lir_batch(
        &mut self,
        rows: &[usize],
        machine: ExportLtoMachine,
        shared: SharedAlloc<'static>,
        alloc: Alloc<'_>,
    ) -> Result<
        Vec<
            (
                blaze_ladder::run::make_one::BuiltLir<SharedAlloc<'static>>,
                Vec<(ItemKey, Vec<u8, SharedAlloc<'static>>), SharedAlloc<'static>>,
            ),
            SharedAlloc<'static>,
        >,
        blaze_ladder::run::make_one::export_lto::ExportLtoError,
    > {
        use blaze_ladder::run::make_one::export_lto::{ExportLtoError, MakerLirBuilder};

        if rows.len() <= 16 || self.worker_count <= 1 {
            let mut out = Vec::with_capacity_in(rows.len(), shared);
            let mut unified_frame: Option<Frame> = None;
            let mut scratch_frame: Option<Frame> = None;
            let snapshot = self.crates.snapshot();
            for &row in rows {
                let tabled = self.walk.tabled(row);
                let symbol = self.walk.symbol(row);
                if self.ids.runnable(tabled).is_err() {
                    return Err(ExportLtoError::NotRunnable { symbol: symbol.0, tabled });
                }
                if let Some(built) = try_build_unified_lir_for_row(
                    self.sync_typed,
                    snapshot,
                    Some(self.dep_bzir_pool),
                    self.shared_front,
                    self.records,
                    self.builder.settings,
                    machine,
                    &mut unified_frame,
                    &mut scratch_frame,
                    tabled,
                    self.walk.name(row),
                    shared,
                    &mut self.unified_stats,
                ) {
                    if let Err(error) = blaze_lir::verify(built.func.view()) {
                        return Err(ExportLtoError::Verify { symbol: symbol.0, error });
                    }
                    out.push((built, Vec::new_in(shared)));
                    continue;
                }
                let ids = self.ids;
                let mut seq = MakerLirBuilder::new(self.walk, self.maker, |t| ids.runnable(t).ok());
                let mut one = seq.build_lir_batch(&[row], machine, shared, alloc)?;
                if let Some(pair) = one.pop() {
                    out.push(pair);
                }
            }
            return Ok(out);
        }

        // Pre-validate runnable proofs and group jobs by `tabled` so workers reuse warm
        // per-`tabled` TypeckBody caches across monomorphizations.
        struct LirJob {
            pos: usize,
            row: usize,
            tabled: ItemKey,
            symbol: CodeSymbol,
            proof: crate::run_ids::Runnable,
            name: Vec<u8, SharedAlloc<'static>>,
            enclosers: crate::test_drive::suite_cache::LocalEnclosers,
        }
        let mut jobs: Vec<LirJob, SharedAlloc<'static>> = Vec::with_capacity_in(rows.len(), shared);
        for (pos, &row) in rows.iter().enumerate() {
            let tabled = self.walk.tabled(row);
            let symbol = self.walk.symbol(row);
            let Some(proof) = self.ids.runnable(tabled).ok() else {
                return Err(ExportLtoError::NotRunnable { symbol: symbol.0, tabled });
            };
            let mut name = Vec::with_capacity_in(self.walk.name(row).len(), shared);
            name.extend_from_slice(self.walk.name(row));
            let enclosers = crate::test_drive::suite_cache::local_enclosers_of(self.walk, row, tabled);
            jobs.push(LirJob { pos, row, tabled, symbol, proof, name, enclosers });
        }
        // LPT (Longest-Processing-Time-first) ordering by `(monomorph_count, max_name_len)` per
        // `tabled` group while keeping each `tabled` group contiguous for warm per-`tabled`
        // `TypeckBody` caches, breaking ties deterministically by `(tabled, symbol, pos)` (Rule 25).
        let mut group_weight: Map<ItemKey, (usize, usize), FixedState, Alloc<'_>> =
            Map::new(MapOpts { hasher: FixedState, alloc, capacity: Some(jobs.len()) });
        for job in jobs.iter() {
            let entry = group_weight.entry(job.tabled).or_insert((0, 0));
            entry.0 = entry.0.saturating_add(1);
            entry.1 = entry.1.max(job.name.len());
        }
        jobs.sort_unstable_by(|a, b| {
            let wa = group_weight.get(&a.tabled).copied().unwrap_or((0, 0));
            let wb = group_weight.get(&b.tabled).copied().unwrap_or((0, 0));
            wb.cmp(&wa)
                .then_with(|| a.tabled.cmp(&b.tabled))
                .then_with(|| b.name.len().cmp(&a.name.len()))
                .then_with(|| a.symbol.0.cmp(&b.symbol.0))
                .then_with(|| a.pos.cmp(&b.pos))
        });

        let active_workers = self.worker_count.min(jobs.len());
        let Some(worker_nz) = core::num::NonZeroUsize::new(active_workers) else {
            return Ok(Vec::new_in(shared));
        };
        let procs_asked = bstd::sync::chan::owned::<usize, _>("blaze build: LTO LIR procs asks", worker_nz, shared);
        let mut procs_answers: Vec<bstd::sync::chan::OwnedChan<ExportProcsAnswer, SharedAlloc<'static>>, SharedAlloc<'static>> =
            Vec::with_capacity_in(active_workers, shared);
        for _ in 0..active_workers {
            procs_answers.push(bstd::sync::chan::owned(
                "blaze build: LTO LIR procs answer",
                core::num::NonZeroUsize::MIN,
                shared,
            ));
        }

        enum WorkerLirErr {
            Verify { symbol: [u8; 32], error: blaze_lir::VerifyError },
            BuildFailedRow { row: usize, why: String<SharedAlloc<'static>> },
            /// The worker built nothing more (its names records, a frame, its task, or a proc
            /// answer it was owed): the export returns this cause.
            Fault(LirWorkerFault),
        }

        /// `first` kept, `next` given to `ignored` when a first error is already kept.
        fn keep_first(first: Option<WorkerLirErr>, next: WorkerLirErr) -> Option<WorkerLirErr> {
            match first {
                None => Some(next),
                Some(first) => {
                    bstd::error::ignored(next, Ignore::AfterFailure);
                    Some(first)
                }
            }
        }

        type WorkerLirItem = Result<
            (
                usize,
                blaze_ladder::run::make_one::BuiltLir<SharedAlloc<'static>>,
                Vec<(ItemKey, Vec<u8, SharedAlloc<'static>>), SharedAlloc<'static>>,
            ),
            WorkerLirErr,
        >;

        struct WorkerDoneGuard<'a>(&'a core::sync::atomic::AtomicUsize);
        impl Drop for WorkerDoneGuard<'_> {
            fn drop(&mut self) {
                self.0.fetch_add(1, core::sync::atomic::Ordering::Release);
            }
        }

        const LTO_WORKER_FRAME_RESERVE: usize = 1 << 30;
        const LTO_WORKER_SCRATCH_RESERVE: usize = 128 << 20;
        const LTO_WORKER_SCRATCH_TRIM: usize = 16 << 20;
        const LTO_WORKER_SCRATCH_KEEP: usize = 4 << 20;

        let jobs_slice = jobs.as_slice();
        let next = bstd::sync::CachePadded::new(core::sync::atomic::AtomicUsize::new(0));
        let next_ref = &next;
        let done_workers = core::sync::atomic::AtomicUsize::new(0);
        let done_ref = &done_workers;
        let unified_hits_atomic = core::sync::atomic::AtomicU64::new(0);
        let unified_hits_ref = &unified_hits_atomic;
        let legacy_fallback_atomic = core::sync::atomic::AtomicU64::new(0);
        let legacy_fallback_ref = &legacy_fallback_atomic;
        let root = self.root;
        let clock = self.clock;
        let crates = self.crates;
        let sync_typed = self.sync_typed;
        let dep_bzir_pool = self.dep_bzir_pool;
        let shared_front = self.shared_front;
        let builder = self.builder;
        let maker_entry = self.maker_entry;
        let maker_start = self.maker_start;
        let heap = self.heap;
        let asked_ref = &procs_asked;
        let answers_slice = procs_answers.as_slice();

        let scope = self.cx.scope();
        let mut handles = Vec::with_capacity_in(active_workers, shared);
        for (worker_id, answer_ref) in answers_slice.iter().enumerate() {
            handles.push(scope.may_overlap(
                "export: LTO LIR worker",
                crate::parallel_walk::WORKER_SCRATCH,
                move |wcx: &Cx| -> Result<Vec<WorkerLirItem, SharedAlloc<'static>>, core::convert::Infallible> {
                    let _done_guard = WorkerDoneGuard(done_ref);
                    let budget = WorkerEpochBudget::EXPORT_DEFAULT;
                    let mut local: Vec<WorkerLirItem, SharedAlloc<'static>> = Vec::new_in(shared);
                    let mut worker_unified_stats = crate::run_parent::UnifiedFastPathStats::default();
                    let mut unified_frame: Option<Frame> = None;
                    let mut unified_scratch: Option<Frame> = None;
                    let mut worker_frame = match Frame::with_reserve(LTO_WORKER_FRAME_RESERVE, bstd::mem::Tag::Other) {
                        Ok(frame) => frame,
                        Err(why) => {
                            local.push(Err(WorkerLirErr::Fault(LirWorkerFault::Frame { worker: worker_id, what: "epoch frame", why })));
                            return Ok(local);
                        }
                    };
                    let mut reset_at = budget.frame_headroom;
                    let mut carry: Option<(usize, usize)> = None;

                    'epoch: loop {
                        worker_frame.reset();
                        worker_frame.trim(budget.frame_keep);
                        let seen: &TreesSeen = worker_frame.alloc(TreesSeen::default());
                        let worker_procs = ExportWorkerProcs {
                            worker: worker_id,
                            cx: wcx,
                            clock,
                            frame: &worker_frame,
                            procs_asked: asked_ref,
                            procs_answer: answer_ref,
                            got: core::cell::OnceCell::new(),
                        };
                        let names = match run_names::names_in(
                            wcx,
                            root,
                            crates,
                            crate::job_texts::Procs::ByNeed(&worker_procs),
                            seen,
                            &worker_frame,
                        ) {
                            Ok(n) => n,
                            Err(why) => {
                                local.push(Err(WorkerLirErr::Fault(LirWorkerFault::Names { worker: worker_id, why })));
                                break 'epoch;
                            }
                        };
                        let reader = sync_typed.reader_persisting(wcx, crates.snapshot(), heap.alloc(), shared);
                        let mut maker: Maker<'_, crate::run_ids::Runnable, SharedTyping<_>> = Maker::of_start(
                            names,
                            maker_entry,
                            maker_start,
                            SharedTyping::new(reader, shared_front, heap.alloc()),
                            builder,
                            Some(blaze_ladder::run::make_one::MakeWatch::silent()),
                            heap.alloc(),
                        );
                        let mut makes = 0usize;
                        let mut scratch_frame = match Frame::with_reserve(LTO_WORKER_SCRATCH_RESERVE, bstd::mem::Tag::Other) {
                            Ok(f) => f,
                            Err(why) => {
                                local.push(Err(WorkerLirErr::Fault(LirWorkerFault::Frame { worker: worker_id, what: "scratch frame", why })));
                                break 'epoch;
                            }
                        };

                        loop {
                            let (j_start, j_end) = if let Some(range) = carry.take() {
                                range
                            } else {
                                let Some(range) = steal_next_batch(next_ref, 4, jobs_slice.len()) else {
                                    break 'epoch;
                                };
                                range
                            };
                            for j_idx in j_start..j_end {
                                let Some(job) = jobs_slice.get(j_idx) else { continue };
                                if let Some(built) = try_build_unified_lir_for_row(
                                    sync_typed,
                                    crates.snapshot(),
                                    Some(dep_bzir_pool),
                                    shared_front,
                                    names.records,
                                    builder.settings,
                                    machine,
                                    &mut unified_frame,
                                    &mut unified_scratch,
                                    job.tabled,
                                    job.name.as_slice(),
                                    shared,
                                    &mut worker_unified_stats,
                                ) {
                                    if let Err(err) = blaze_lir::verify(built.func.view()) {
                                        local.push(Err(WorkerLirErr::Verify {
                                            symbol: job.symbol.0,
                                            error: err,
                                        }));
                                    } else {
                                        local.push(Ok((job.pos, built, Vec::new_in(shared))));
                                    }
                                    continue;
                                }
                                scratch_frame.reset();
                                if scratch_frame.committed() > LTO_WORKER_SCRATCH_TRIM {
                                    scratch_frame.trim(LTO_WORKER_SCRATCH_KEEP);
                                }
                                let sc_erased = Erased::new(&scratch_frame);
                                let sc_alloc = sc_erased.handle();
                                if let Some(prog) = maker.program() {
                                    prog.attach_shared(shared_front);
                                }
                                if !job.enclosers.locals().is_empty() {
                                    maker.prepare_local(job.enclosers.locals(), job.enclosers.enclosers());
                                }
                                if let Some(prog) = maker.program() {
                                    prog.attach_shared(shared_front);
                                }
                                let mut lto_decl = blaze_ladder::body_ids::DeclaredList::new_in(sc_alloc);
                                let built_res = maker.build_lir_with_reach_in(
                                    &job.proof,
                                    job.tabled,
                                    job.name.as_slice(),
                                    Some(&mut lto_decl),
                                    shared,
                                );
                                if let Some(prog) = maker.program() {
                                    prog.attach_shared(shared_front);
                                }
                                match built_res {
                                    Ok(mut built) => {
                                        makes = makes.saturating_add(1);
                                        if makes == 1 {
                                            reset_at = budget.first_make_reset_at(worker_frame.used());
                                        }
                                        let mut declared: Vec<(ItemKey, Vec<u8, SharedAlloc<'static>>), SharedAlloc<'static>> =
                                            Vec::with_capacity_in(lto_decl.len(), shared);
                                        for di in 0..lto_decl.len() {
                                            let (dt, dn) = lto_decl.row(di);
                                            let mut copied = Vec::with_capacity_in(dn.len(), shared);
                                            copied.extend_from_slice(dn);
                                            declared.push((dt, copied));
                                        }
                                        // A rewritten body is verified by `prepare_built_lir_in_place`
                                        // itself (`Ok(true)`); an unchanged one is verified here.
                                        // Both steps fail with the same `VerifyError`. The
                                        // `Verified` proof borrows `built.func` and `BuiltLir`
                                        // holds a plain `Func`, so the proof cannot travel with
                                        // `built` yet (it did not before either).
                                        let verified: Result<(), blaze_lir::VerifyError> = match blaze_ladder::run::make_one::export_lto::prepare_built_lir_in_place(
                                            &mut built,
                                            machine,
                                            sc_alloc,
                                        ) {
                                            Ok(true) => Ok(()),
                                            Ok(false) => blaze_lir::verify(built.func.view()).map(|_proof| ()),
                                            Err(error) => Err(error),
                                        };
                                        match verified {
                                            Ok(()) => local.push(Ok((job.pos, built, declared))),
                                            Err(error) => local.push(Err(WorkerLirErr::Verify { symbol: job.symbol.0, error })),
                                        }
                                    }
                                    Err(why) => {
                                        if makes > 0 {
                                            // A prior job in this worker epoch may have exhausted
                                            // `worker_frame` or recorded a `names.records.log()`
                                            // error (`RecordsVoid`); re-run this job once in a
                                            // clean fresh epoch before reporting failure.
                                            bstd::error::ignored(why, Ignore::ReplayedOnCoordinator);
                                            carry = Some((j_idx, j_end));
                                            continue 'epoch;
                                        }
                                        // The `RunError` is not `Send`: the coordinator replays this
                                        // row to return it (below), keeping `why_str` for diagnostics
                                        // if the coordinator replay unexpectedly succeeds.
                                        let why_str = export_err_string(format_args!("{why}"), shared);
                                        bstd::error::ignored(why, Ignore::ReplayedOnCoordinator);
                                        local.push(Err(WorkerLirErr::BuildFailedRow {
                                            row: job.row,
                                            why: why_str,
                                        }));
                                        if j_idx + 1 < j_end {
                                            carry = Some((j_idx + 1, j_end));
                                        }
                                        continue 'epoch;
                                    }
                                }
                                let (live_bodies, store_tys) =
                                    maker.program().map_or((0, 0), |p| p.worker_epoch_load());
                                if !matches!(
                                    budget.check(worker_frame.used(), reset_at, live_bodies, store_tys),
                                    EpochReset::Continue
                                ) {
                                    if j_idx + 1 < j_end {
                                        carry = Some((j_idx + 1, j_end));
                                    }
                                    continue 'epoch;
                                }
                            }
                        }
                    }
                    unified_hits_ref.fetch_add(worker_unified_stats.unified_hits, core::sync::atomic::Ordering::Relaxed);
                    legacy_fallback_ref.fetch_add(worker_unified_stats.legacy_fallback, core::sync::atomic::Ordering::Relaxed);
                    Ok(local)
                },
            ));
        }

        // Serve any proc-macro runner requests while workers run. An answer not taken in time is
        // a fault of the batch (the worker's own wait then ends and it builds nothing more).
        let mut first_err: Option<WorkerLirErr> = None;
        while done_workers.load(core::sync::atomic::Ordering::Acquire) < active_workers {
            while let Ok(worker_id) = procs_asked.try_recv() {
                let answer: ExportProcsAnswer =
                    self.procs.procs().map_err(|why| export_err_string(format_args!("{why}"), shared));
                if let Some(ch) = procs_answers.get(worker_id) {
                    let by = self.cx.until(bstd::Deadline::after(self.clock.now().since_start(), crate::parallel_walk::HAND_WAIT));
                    if let Err(stopped) = hand_procs_answer(ch, &by, answer) {
                        first_err = keep_first(first_err, WorkerLirErr::Fault(LirWorkerFault::ProcsAnswer { worker: worker_id, stopped }));
                    }
                }
            }
            std::thread::yield_now();
        }
        // Drain any trailing proc request before joining.
        while let Ok(worker_id) = procs_asked.try_recv() {
            let answer: ExportProcsAnswer =
                self.procs.procs().map_err(|why| export_err_string(format_args!("{why}"), shared));
            if let Some(ch) = procs_answers.get(worker_id) {
                let by = self.cx.until(bstd::Deadline::after(self.clock.now().since_start(), crate::parallel_walk::HAND_WAIT));
                if let Err(stopped) = hand_procs_answer(ch, &by, answer) {
                    first_err = keep_first(first_err, WorkerLirErr::Fault(LirWorkerFault::ProcsAnswer { worker: worker_id, stopped }));
                }
            }
        }

        let mut slots: Vec<
            Option<(
                blaze_ladder::run::make_one::BuiltLir<SharedAlloc<'static>>,
                Vec<(ItemKey, Vec<u8, SharedAlloc<'static>>), SharedAlloc<'static>>,
            )>,
            SharedAlloc<'static>,
        > = Vec::with_capacity_in(rows.len(), shared);
        for _ in 0..rows.len() {
            slots.push(None);
        }
        for handle in handles {
            match handle.join(self.cx) {
                Ok(part) => {
                    for item in part {
                        match item {
                            Ok((pos, built, declared)) => {
                                if let Some(slot) = slots.get_mut(pos) {
                                    *slot = Some((built, declared));
                                }
                            }
                            Err(e) => first_err = keep_first(first_err, e),
                        }
                    }
                }
                Err(why) => first_err = keep_first(first_err, WorkerLirErr::Fault(LirWorkerFault::Task(why))),
            }
        }
        if let Err(why) = scope.join(self.cx) {
            first_err = keep_first(first_err, WorkerLirErr::Fault(LirWorkerFault::Task(why)));
        }
        self.unified_stats.merge(crate::run_parent::UnifiedFastPathStats {
            unified_hits: unified_hits_atomic.load(core::sync::atomic::Ordering::Relaxed),
            legacy_fallback: legacy_fallback_atomic.load(core::sync::atomic::Ordering::Relaxed),
        });
        if let Some(err) = first_err {
            return match err {
                WorkerLirErr::Verify { symbol, error } => Err(ExportLtoError::Verify { symbol, error }),
                WorkerLirErr::Fault(fault) => {
                    // `ExportLtoError` cannot hold a CLI worker's cause: the builder keeps it and
                    // the export returns it in place of this error (`ExportCliError::LtoWorker`).
                    let worker_lost = rows.first().map_or([0u8; 32], |&row| self.walk.symbol(row).0);
                    if let Some(earlier) = self.worker_fault.replace(fault) {
                        bstd::error::ignored(earlier, Ignore::AfterFailure);
                    }
                    Err(ExportLtoError::BadRef { symbol: worker_lost, what: "a parallel LTO LIR worker failed; engine_export.rs returns its cause", ref_id: 0 })
                }
                WorkerLirErr::BuildFailedRow { row: bad_row, why } => {
                    // Replay the single failing row on the coordinator maker to return the exact
                    // structured `RunError` without sending non-`Send` errors across threads.
                    let mut seq = blaze_ladder::run::make_one::export_lto::MakerLirBuilder::new(
                        self.walk,
                        self.maker,
                        |tabled| self.ids.runnable(tabled).ok(),
                    );
                    let _ = seq.build_lir_batch(&[bad_row], machine, shared, alloc)?;
                    let detail = export_err_string(
                        format_args!(
                            "parallel LTO LIR build failed on worker (row {bad_row}) but succeeded on coordinator: {}",
                            why.as_str()
                        ),
                        shared,
                    );
                    Err(ExportLtoError::BuildLir {
                        symbol: self.walk.symbol(bad_row).0,
                        error: RunError::PriorEnsureFailure {
                            key: self.walk.tabled(bad_row),
                            first: detail.as_str().into(),
                            scope: blaze_ladder::scope::Scope::Suite,
                        },
                    })
                }
            };
        }

        let mut out = Vec::with_capacity_in(rows.len(), shared);
        for (pos, slot) in slots.into_iter().enumerate() {
            let Some(pair) = slot else {
                let symbol = rows.get(pos).map_or([0u8; 32], |&row| self.walk.symbol(row).0);
                return Err(ExportLtoError::BadRef {
                    symbol,
                    what: "parallel LTO LIR worker missed row",
                    ref_id: u32::try_from(pos).unwrap_or(u32::MAX),
                });
            };
            out.push(pair);
        }
        Ok(out)
    }

    fn prepare_routines(
        &self,
    ) -> Result<Option<blaze_ladder::front2::builtins_shim::BoundRef<'_>>, blaze_ladder::code_records::CodeRecordError> {
        self.maker.prepare_routines()
    }
}

type ExportProcsAnswer = Result<&'static crate::proc_runner::ProcRunner<'static>, String<SharedAlloc<'static>>>;

struct ExportWorkerProcs<'c, 'f> {
    worker: usize,
    cx: &'c Cx,
    clock: &'c bstd::clock::Clock,
    frame: &'f Frame,
    procs_asked: &'c bstd::sync::chan::OwnedChan<usize, SharedAlloc<'static>>,
    procs_answer: &'c bstd::sync::chan::OwnedChan<ExportProcsAnswer, SharedAlloc<'static>>,
    got: core::cell::OnceCell<crate::job_texts::MadeProcs<'f>>,
}

impl<'f> crate::job_texts::ProcsByNeed<'f> for ExportWorkerProcs<'_, 'f> {
    fn procs(&self) -> crate::job_texts::MadeProcs<'f> {
        *self.got.get_or_init(|| {
            let by = self.cx.until(bstd::Deadline::after(self.clock.now().since_start(), EXPORT_PROCS_WAIT));
            let waiting = by.span("blaze build: wait for proc-macro runner");
            if self.procs_asked.send(&waiting, self.worker).is_err() {
                return Err("no proc-macro runner: export worker channel closed before request was taken (engine_export.rs)");
            }
            match self.procs_answer.recv(&waiting) {
                Ok(Ok(runner)) => Ok(runner),
                Ok(Err(why)) => Err(self.frame.alloc_str(why.as_str())),
                Err(_) => Err("no proc-macro runner: export worker channel closed or timed out awaiting answer (engine_export.rs)"),
            }
        })
    }
}

fn export_err_string(why: fmt::Arguments<'_>, alloc: SharedAlloc<'static>) -> String<SharedAlloc<'static>> {
    use core::fmt::Write as _;
    let mut s = String::new_in(alloc);
    let _ = write!(s, "{why}");
    s
}

/// Shared [`crate::parallel_walk::WorkerMakerFactory`] for native AOT walks in `engine_export.rs`.
struct ExportWorkerFactory<'c, 'f, 'p, 'b> {
    cx: &'c Cx,
    clock: &'c bstd::clock::Clock,
    root: &'c bstd::fs::Dir<bstd::fs::ReadWrite>,
    crates: run_names::RunCrates<'f>,
    sync_typed: crate::engine_body_record::SyncTypedFrom<'f>,
    dep_bzir_pool: Option<&'c DepBodyIrPool>,
    procs: &'c dyn crate::job_texts::ProcsByNeed<'p>,
    builder: &'b blaze_ladder::code_records::Builder,
    maker_entry: Option<ItemKey>,
    maker_start: blaze_ladder::run::special::MakerStart,
    lto_lir_mode: Option<(ExportLtoMachine, EmitMode)>,
    procs_asked: bstd::sync::chan::OwnedChan<usize, SharedAlloc<'static>>,
    procs_answers: Vec<bstd::sync::chan::OwnedChan<ExportProcsAnswer, SharedAlloc<'static>>, SharedAlloc<'static>>,
    unified_hits: core::sync::atomic::AtomicU64,
    unified_fallbacks: core::sync::atomic::AtomicU64,
    hit_program_bzir: blaze_core::lock::Lock<Vec<blaze_cas::Key, SharedAlloc<'static>>>,
    heap: &'static blaze_own::Heap,
}

impl<'c, 'f, 'p, 'b> ExportWorkerFactory<'c, 'f, 'p, 'b> {
    #[expect(clippy::too_many_arguments, reason = "constructs export worker factory over shared read-only program handles")]
    fn new(
        cx: &'c Cx,
        clock: &'c bstd::clock::Clock,
        root: &'c bstd::fs::Dir<bstd::fs::ReadWrite>,
        crates: run_names::RunCrates<'f>,
        sync_typed: crate::engine_body_record::SyncTypedFrom<'f>,
        dep_bzir_pool: Option<&'c DepBodyIrPool>,
        procs: &'c dyn crate::job_texts::ProcsByNeed<'p>,
        builder: &'b blaze_ladder::code_records::Builder,
        maker_entry: Option<ItemKey>,
        maker_start: blaze_ladder::run::special::MakerStart,
        lto_lir_mode: Option<(ExportLtoMachine, EmitMode)>,
        worker_budget: usize,
        heap: &'static blaze_own::Heap,
    ) -> Self {
        let shared = heap.shared();
        let cap = worker_budget.clamp(1, crate::parallel_walk::MAX_WORKERS);
        let worker_nz = core::num::NonZeroUsize::new(cap).unwrap_or(core::num::NonZeroUsize::MIN);
        let procs_asked = bstd::sync::chan::owned::<usize, _>("blaze build: export procs asks", worker_nz, shared);
        let mut procs_answers = Vec::with_capacity_in(cap, shared);
        for _ in 0..cap {
            procs_answers.push(bstd::sync::chan::owned(
                "blaze build: export procs answer",
                core::num::NonZeroUsize::MIN,
                shared,
            ));
        }
        Self {
            cx,
            clock,
            root,
            crates,
            sync_typed,
            dep_bzir_pool,
            procs,
            builder,
            maker_entry,
            maker_start,
            lto_lir_mode,
            procs_asked,
            procs_answers,
            unified_hits: core::sync::atomic::AtomicU64::new(0),
            unified_fallbacks: core::sync::atomic::AtomicU64::new(0),
            hit_program_bzir: blaze_core::lock::Lock::new("blaze build: hit program bzir01", Vec::new_in(shared)),
            heap,
        }
    }

    fn unified_stats(&self) -> crate::run_parent::UnifiedFastPathStats {
        crate::run_parent::UnifiedFastPathStats {
            unified_hits: self.unified_hits.load(core::sync::atomic::Ordering::Relaxed),
            legacy_fallback: self.unified_fallbacks.load(core::sync::atomic::Ordering::Relaxed),
        }
    }

    fn drain_hit_program_bzir<'a>(&self, out: &mut AVec<'a, blaze_cas::Key>) {
        let mut guard = self.hit_program_bzir.lock();
        out.extend_from_slice(guard.as_slice());
        guard.clear();
    }

    fn record_hit_program_bzir(&self, key: blaze_cas::Key) {
        let mut guard = self.hit_program_bzir.lock();
        if guard.len() < MAX_DEP_BZIR_ATTEMPTED {
            guard.push(key);
        }
    }
}

impl<'c, 'f, 'p, 'b> crate::parallel_walk::WorkerMakerFactory for ExportWorkerFactory<'c, 'f, 'p, 'b> {
    type Grant = crate::run_ids::Runnable;
    type Typing<'w> = SharedTyping<crate::engine_body_record::SnapshotTyped<'w>>
    where
        Self: 'w;
    type PendingBatch = crate::engine_body_record::WorkerTypedBatch;

    fn make_epoch<'w>(
        &'w self,
        worker: usize,
        wcx: &'w Cx,
        frame: &'w Frame,
        shared_front: &SharedLazyFrontHandle,
    ) -> Result<Maker<'w, Self::Grant, Self::Typing<'w>>, crate::parallel_walk::WorkerInitError> {
        let shared = self.heap.shared();
        let seen: &'w TreesSeen = frame.alloc(TreesSeen::default());
        let names = if let Some(answer_ch) = self.procs_answers.get(worker) {
            let worker_procs: &'w ExportWorkerProcs<'w, 'w> = frame.alloc(ExportWorkerProcs {
                worker,
                cx: wcx,
                clock: self.clock,
                frame,
                procs_asked: &self.procs_asked,
                procs_answer: answer_ch,
                got: core::cell::OnceCell::new(),
            });
            run_names::names_in(
                wcx,
                self.root,
                self.crates,
                crate::job_texts::Procs::ByNeed(worker_procs),
                seen,
                frame,
            )
        } else {
            run_names::names_in(wcx, self.root, self.crates, crate::job_texts::Procs::None, seen, frame)
        }
        .map_err(|why| {
            crate::parallel_walk::WorkerInitError::of(export_err_string(
                format_args!("export worker names init failed: {why}"),
                shared,
            ))
        })?;

        let reader = self.sync_typed.reader_persisting(wcx, self.crates.snapshot(), self.heap.alloc(), shared);
        let mut maker: Maker<'w, Self::Grant, Self::Typing<'w>> = Maker::of_start(
            names,
            self.maker_entry,
            self.maker_start,
            SharedTyping::new(reader, shared_front, self.heap.alloc()),
            self.builder,
            Some(blaze_ladder::run::make_one::MakeWatch::silent()),
            self.heap.alloc(),
        );
        if let Some((machine, emit_mode)) = self.lto_lir_mode {
            match emit_mode {
                EmitMode::LirOnly => maker.enable_lto_lir_only(machine, shared),
                EmitMode::Full => maker.enable_lto_lir_capture(machine, shared),
            }
        }
        Ok(maker)
    }

    fn take_pending<'w>(&self, maker: &mut Maker<'w, Self::Grant, Self::Typing<'w>>) -> Option<Self::PendingBatch>
    where
        Self: 'w,
    {
        maker.typing().kept.take_pending()
    }

    fn try_make_unified<'w>(
        &'w self,
        shared_front: &SharedLazyFrontHandle,
        records: &'w blaze_ladder::front2::source::Records<'w>,
        tabled: ItemKey,
        name: &[u8],
        entry: &mut AVec<'_, u8>,
        fn_frame: &mut Option<Frame>,
        scratch_frame: &mut Option<Frame>,
    ) -> crate::parallel_walk::UnifiedMakeOutcome {
        let Some(dep_bzir_pool) = self.dep_bzir_pool else {
            return crate::parallel_walk::UnifiedMakeOutcome::Fallback;
        };
        let (lto_machine, emit_mode) = match self.lto_lir_mode {
            Some((m, mode)) => (Some(m), mode),
            None => (None, EmitMode::Full),
        };
        let mut local_stats = crate::run_parent::UnifiedFastPathStats::default();
        let mut hit_prog: Option<blaze_cas::Key> = None;
        let outcome = try_make_unified_impl(
            self.sync_typed,
            self.crates.snapshot(),
            Some(dep_bzir_pool),
            shared_front,
            records,
            self.builder,
            lto_machine,
            emit_mode,
            fn_frame,
            scratch_frame,
            tabled,
            name,
            entry,
            self.heap.shared(),
            &mut local_stats,
            &mut hit_prog,
        );
        if local_stats.unified_hits > 0 {
            self.unified_hits.fetch_add(local_stats.unified_hits, core::sync::atomic::Ordering::Relaxed);
        }
        if local_stats.legacy_fallback > 0 {
            self.unified_fallbacks.fetch_add(local_stats.legacy_fallback, core::sync::atomic::Ordering::Relaxed);
        }
        if let Some(cas_key) = hit_prog {
            self.record_hit_program_bzir(cas_key);
        }
        outcome
    }

    fn maybe_encode_dep_body_ir<'w>(
        &self,
        maker: &mut Maker<'w, Self::Grant, Self::Typing<'w>>,
        tabled: ItemKey,
        shared: SharedAlloc<'static>,
    ) -> Option<crate::parallel_walk::NativeDepBodyIr>
    where
        Self: 'w,
    {
        let dep_bzir_pool = self.dep_bzir_pool?;
        let (ir_key, class) = self.sync_typed.ids.dep_body_ir_key(tabled)?;
        if self.crates.snapshot().get(blaze_drive::Key(ir_key.0)).ok().flatten().is_some() {
            if matches!(class, blaze_ladder::code_records::CodeClass::Program) {
                self.record_hit_program_bzir(ir_key);
            }
            return None;
        }
        if !dep_bzir_pool.try_claim(tabled) {
            return None;
        }
        let bytes = maker.encode_bzir01_in(tabled, shared)?;
        dep_bzir_pool.insert_bytes(tabled, bytes.as_slice());
        Some(crate::parallel_walk::NativeDepBodyIr { key: ir_key, class, bytes })
    }

    fn poll_coordinator(&self) {
        let shared = self.heap.shared();
        while let Ok(worker_id) = self.procs_asked.try_recv() {
            let answer: ExportProcsAnswer =
                self.procs.procs().map_err(|why| export_err_string(format_args!("{why}"), shared));
            if let Some(ch) = self.procs_answers.get(worker_id) {
                let by = self.cx.until(bstd::Deadline::after(
                    self.clock.now().since_start(),
                    crate::parallel_walk::HAND_WAIT,
                ));
                if let Err(stopped) = hand_procs_answer(ch, &by, answer) {
                    bstd::error::ignored(stopped, Ignore::ProcsAnswerNotTaken);
                }
            }
        }
    }

    fn close_coordinator(&self) {
        self.procs_asked.close();
        for ch in self.procs_answers.iter() {
            ch.close();
        }
    }
}

/// Domain separator for persisted `BZTV` verified-entry cache pointers on `blaze build`.
const EXPORT_VERIFIED_DOMAIN: &str = "blaze build verified cache 1";

/// Single shared Pillar #1 `UnifiedCatalog` / `MonoWorker` (`BZIR01`) lowering path used by both
/// serial ramp-up (`ExportUnifiedState::try_make`) and parallel workers
/// (`ExportWorkerFactory::try_make_unified`, Rule 30).
#[expect(clippy::too_many_arguments, reason = "shared Pillar #1 unified BZIR01 lowering over snapshot, dep pool, shared front, builder, and reusable frames")]
fn try_make_unified_impl<'n>(
    sync_typed: crate::engine_body_record::SyncTypedFrom<'_>,
    snapshot: &crate::store::StoreSnapshot,
    dep_bzir_pool: Option<&DepBodyIrPool>,
    shared_front: &SharedLazyFrontHandle,
    records: &'n blaze_ladder::front2::source::Records<'n>,
    builder: &blaze_ladder::code_records::Builder,
    lto_machine: Option<ExportLtoMachine>,
    emit_mode: EmitMode,
    fn_frame_slot: &mut Option<Frame>,
    scratch_frame_slot: &mut Option<Frame>,
    tabled: ItemKey,
    name: &[u8],
    entry: &mut AVec<'_, u8>,
    shared: SharedAlloc<'static>,
    stats: &mut crate::run_parent::UnifiedFastPathStats,
    hit_program_bzir: &mut Option<blaze_cas::Key>,
) -> crate::parallel_walk::UnifiedMakeOutcome {
    use crate::parallel_walk::UnifiedMakeOutcome;

    let pooled_ir = dep_bzir_pool.and_then(|pool| pool.get(tabled));
    let ir = if let Some(found) = crate::run_parent::lookup_verified_unified(
        sync_typed.ids,
        sync_typed.records,
        tabled,
        |key| snapshot.get(key).ok().flatten(),
    ) {
        if let Some((ir_key, blaze_ladder::code_records::CodeClass::Program)) = sync_typed.ids.dep_body_ir_key(tabled) {
            *hit_program_bzir = Some(ir_key);
        }
        found
    } else if let Some(arc) = pooled_ir.as_ref()
        && let Ok(opened) = blaze_body::unified::open(arc.as_slice())
        && opened.owner() == tabled
    {
        opened
    } else {
        stats.record_fallback();
        return UnifiedMakeOutcome::Fallback;
    };
    let Ok(cat_frame) = Frame::with_reserve(1 << 20, bstd::mem::Tag::Other) else {
        stats.record_fallback();
        return UnifiedMakeOutcome::Fallback;
    };
    let cat_erased = Erased::new(&cat_frame);
    let cat_alloc = cat_erased.handle();
    let mut head_keys: AVec<'_, ItemKey> = Vec::new_in(cat_alloc);
    crate::run_parent::collect_unified_head_keys(ir, &mut head_keys);

    let mut owned_heads: AVec<'_, (ItemKey, blaze_ladder::front2::program::lazy::shared::SharedBytes)> =
        Vec::new_in(cat_alloc);
    let mut cat_builder = blaze_ladder::unified::UnifiedCatalogBuilder::new_in(cat_alloc);
    cat_builder.add_verified_body(ir);
    for &hk in head_keys.iter() {
        if let Some(head) = crate::run_parent::probe_cas_extended_head(
            sync_typed.ids,
            sync_typed.records,
            hk,
            |key| snapshot.get(key).ok().flatten(),
        ) {
            cat_builder.add_head_view(hk, head);
        } else if let Some(shared_bytes) = probe_shared_extended_head(shared_front, records, hk) {
            owned_heads.push((hk, shared_bytes));
        }
    }
    for (hk, bytes) in owned_heads.iter() {
        if let Some(head) = crate::run_parent::open_extended_head_from_bzfz(bytes.as_slice(), *hk) {
            cat_builder.add_head_view(*hk, head);
        }
    }
    let Ok(catalog) = cat_builder.build() else {
        stats.record_fallback();
        return UnifiedMakeOutcome::Fallback;
    };
    let fn_frame = match fn_frame_slot.as_mut() {
        Some(f) => f,
        None => {
            let Ok(f) = Frame::with_reserve(16 << 20, bstd::mem::Tag::Other) else {
                stats.record_fallback();
                return UnifiedMakeOutcome::Fallback;
            };
            fn_frame_slot.insert(f)
        }
    };
    match emit_mode {
        EmitMode::Full => {
            if crate::run_parent::try_lower_unified_code_entry(
                &catalog,
                builder,
                fn_frame,
                tabled,
                name,
                entry,
                stats,
            ) {
                UnifiedMakeOutcome::Made { captured_lir: None }
            } else {
                UnifiedMakeOutcome::Fallback
            }
        }
        EmitMode::LirOnly => {
            let Some(mut built) = crate::run_parent::try_lower_unified_built_lir(
                &catalog,
                builder.settings,
                fn_frame,
                tabled,
                name,
                shared,
                stats,
            ) else {
                return UnifiedMakeOutcome::Fallback;
            };
            let out_alloc = *entry.allocator();
            let mut empty_decl = Vec::new_in(out_alloc);
            let mut empty_calls = Vec::new_in(out_alloc);
            let mut empty_vtables = Vec::new_in(out_alloc);
            let empty_reads = blaze_ladder::code_records::reads::ReadList::empty(out_alloc);
            let Ok(stub) = blaze_ladder::body_ids::make_lir_stub_entry(
                &mut empty_decl,
                &[],
                &[],
                &mut empty_calls,
                &mut empty_vtables,
                &empty_reads,
                out_alloc,
            ) else {
                return UnifiedMakeOutcome::Fallback;
            };
            entry.clear();
            entry.extend_from_slice(stub.as_slice());
            let mut captured_lir = None;
            if let Some(machine) = lto_machine {
                let sf = match scratch_frame_slot.as_mut() {
                    Some(f) => f,
                    None => match Frame::with_reserve(4 << 20, bstd::mem::Tag::Other) {
                        Ok(f) => scratch_frame_slot.insert(f),
                        Err(_) => return UnifiedMakeOutcome::Made { captured_lir: None },
                    },
                };
                sf.reset();
                let sc_erased = Erased::new(&*sf);
                if blaze_ladder::run::make_one::export_lto::prepare_built_lir_in_place(
                    &mut built,
                    machine,
                    sc_erased.handle(),
                )
                .is_ok()
                {
                    captured_lir = blaze_ladder::run::make_one::export_lto::encode_built_lir(
                        &built,
                        &[],
                        shared,
                    );
                }
            }
            UnifiedMakeOutcome::Made { captured_lir }
        }
    }
}

/// Reusable Pillar #1 `UnifiedCatalog` / `MonoWorker` (`BZIR01`) fast-path state for `blaze build`.
/// Holds zero-copy CAS access (`SyncTypedFrom` + `StoreSnapshot`), builder settings, a lazily
/// reserved per-function bump frame reset in O(1), optional `BLZLIR02` side-car capture for
/// `EmitMode::LirOnly`, and exact `unified_hits` vs. `legacy_fallback` telemetry.
struct ExportUnifiedState<'h, 'n> {
    sync_typed: crate::engine_body_record::SyncTypedFrom<'h>,
    snapshot: &'h crate::store::StoreSnapshot,
    dep_bzir_pool: &'h DepBodyIrPool,
    shared_front: &'h SharedLazyFrontHandle,
    records: &'n blaze_ladder::front2::source::Records<'n>,
    builder: blaze_ladder::code_records::Builder,
    lto_machine: Option<ExportLtoMachine>,
    emit_mode: EmitMode,
    fn_frame: Option<Frame>,
    scratch_frame: Option<Frame>,
    captured_lir: Option<Vec<u8, SharedAlloc<'static>>>,
    hit_program_bzir: Option<blaze_cas::Key>,
    stats: crate::run_parent::UnifiedFastPathStats,
    shared: SharedAlloc<'static>,
}

impl<'h, 'n> ExportUnifiedState<'h, 'n> {
    #[expect(clippy::too_many_arguments, reason = "constructs Pillar #1 unified export state over read-only snapshot, dep BZIR01 pool, shared front, and builder settings")]
    fn new(
        sync_typed: crate::engine_body_record::SyncTypedFrom<'h>,
        snapshot: &'h crate::store::StoreSnapshot,
        dep_bzir_pool: &'h DepBodyIrPool,
        shared_front: &'h SharedLazyFrontHandle,
        records: &'n blaze_ladder::front2::source::Records<'n>,
        builder: blaze_ladder::code_records::Builder,
        lto_machine: Option<ExportLtoMachine>,
        emit_mode: EmitMode,
        shared: SharedAlloc<'static>,
    ) -> Self {
        Self {
            sync_typed,
            snapshot,
            dep_bzir_pool,
            shared_front,
            records,
            builder,
            lto_machine,
            emit_mode,
            fn_frame: None,
            scratch_frame: None,
            captured_lir: None,
            hit_program_bzir: None,
            stats: crate::run_parent::UnifiedFastPathStats::default(),
            shared,
        }
    }

    fn set_emit_mode(&mut self, mode: EmitMode, lto_machine: Option<ExportLtoMachine>) {
        self.emit_mode = mode;
        self.lto_machine = lto_machine;
    }

    fn take_captured_lir(&mut self) -> Option<Vec<u8, SharedAlloc<'static>>> {
        self.captured_lir.take()
    }

    fn take_hit_program_bzir(&mut self) -> Option<blaze_cas::Key> {
        self.hit_program_bzir.take()
    }

    fn merge_stats(&mut self, other: crate::run_parent::UnifiedFastPathStats) {
        self.stats.merge(other);
    }

    fn stats(&self) -> crate::run_parent::UnifiedFastPathStats {
        self.stats
    }

    /// Attempts to lower `(tabled, name)` directly from zero-copy mmap'd `BZIR01` bytes (or
    /// `DepBodyIrPool`) via `UnifiedCatalog` + `MonoWorker`.
    fn try_make(&mut self, tabled: ItemKey, name: &[u8], entry: &mut AVec<'_, u8>) -> bool {
        self.captured_lir = None;
        self.hit_program_bzir = None;
        match try_make_unified_impl(
            self.sync_typed,
            self.snapshot,
            Some(self.dep_bzir_pool),
            self.shared_front,
            self.records,
            &self.builder,
            self.lto_machine,
            self.emit_mode,
            &mut self.fn_frame,
            &mut self.scratch_frame,
            tabled,
            name,
            entry,
            self.shared,
            &mut self.stats,
            &mut self.hit_program_bzir,
        ) {
            crate::parallel_walk::UnifiedMakeOutcome::Made { captured_lir } => {
                self.captured_lir = captured_lir;
                true
            }
            crate::parallel_walk::UnifiedMakeOutcome::Fallback => false,
        }
    }
}

/// Defers `maker.prepare_local(...)` during serial `Walk::one`, tries the Pillar #1
/// `UnifiedCatalog` / `MonoWorker` (`BZIR01`) fast path before touching legacy `Maker`, and
/// checks `VerifiedCache` (`BZTV`) in O(1) before ever running `verify_instance`.
struct LazyVerifyMaker<'m, 'n, 's, 'e, 'i, 'v, 'u, 'uh> {
    maker: &'m mut Maker<'n, crate::run_ids::Runnable, SharedTyping<crate::engine_body_record::StoreTyped<'n>>>,
    shared: &'s SharedLazyFrontHandle,
    enclosers: &'e crate::test_drive::suite_cache::LocalEnclosers,
    ids: &'i crate::run_ids::RunIds<'i>,
    verified: &'v mut crate::test_cache::VerifiedCache,
    unified: Option<&'u mut ExportUnifiedState<'uh, 'n>>,
    prepared: bool,
    uncached_verifies: usize,
    last_verified_closed: Option<bool>,
}

impl<'m, 'n, 's, 'e, 'i, 'v, 'u, 'uh> LazyVerifyMaker<'m, 'n, 's, 'e, 'i, 'v, 'u, 'uh> {
    fn ensure_prepared(&mut self) {
        if !self.prepared {
            self.prepared = true;
            if let Some(prog) = self.maker.program() {
                prog.attach_shared(self.shared);
            }
            self.maker.prepare_local(self.enclosers.locals(), self.enclosers.enclosers());
            if let Some(prog) = self.maker.program() {
                prog.attach_shared(self.shared);
            }
        }
    }
}

impl blaze_ladder::body_ids::Make for LazyVerifyMaker<'_, '_, '_, '_, '_, '_, '_, '_> {
    type Error = RunError;
    type Grant = crate::run_ids::Runnable;

    fn make(&mut self, grant: &Self::Grant, tabled: ItemKey, name: &[u8], entry: &mut AVec<'_, u8>) -> Result<(), Self::Error> {
        if let Some(unified) = self.unified.as_deref_mut()
            && unified.try_make(tabled, name, entry)
        {
            return Ok(());
        }
        self.ensure_prepared();
        self.maker.make(grant, tabled, name, entry)
    }

    fn make_static(&mut self, grant: &Self::Grant, item: ItemKey, entry: &mut AVec<'_, u8>) -> Result<(), Self::Error> {
        self.ensure_prepared();
        self.maker.make_static(grant, item, entry)
    }

    fn make_thread_local(&mut self, grant: &Self::Grant, item: ItemKey, entry: &mut AVec<'_, u8>) -> Result<(), Self::Error> {
        self.ensure_prepared();
        self.maker.make_thread_local(grant, item, entry)
    }

    fn verify(&mut self, tabled: ItemKey, name: &[u8], entry: &[u8]) -> Result<Option<blaze_ladder::code_records::reads::Verdict>, Self::Error> {
        self.ensure_prepared();
        self.maker.verify(tabled, name, entry)
    }

    fn verify_keyed(&mut self, key: CodeKey, under: CodeKey, tabled: ItemKey, name: &[u8], entry: &[u8]) -> Result<Option<blaze_ladder::code_records::reads::Verdict>, Self::Error> {
        if self.verified.contains(key, under) {
            return Ok(Some(blaze_ladder::code_records::reads::Verdict::Holds));
        }
        self.uncached_verifies = self.uncached_verifies.saturating_add(1);
        self.ensure_prepared();
        let verdict = self.maker.verify(tabled, name, entry)?;
        if matches!(verdict, Some(blaze_ladder::code_records::reads::Verdict::Holds)) {
            let is_closed = record_verified_any(self.verified, key, under, tabled, name, entry, self.ids);
            self.last_verified_closed = Some(is_closed);
        }
        Ok(verdict)
    }
}

/// Coordinator-side `Walk::begin` verifier that ONLY checks `VerifiedCache` in O(1) and defers
/// every cache miss onto the parallel worker pool via [`crate::parallel_walk::NativeVerifyCandidate`].
/// Holds no `&mut Maker`, statically preventing synchronous `Maker::verify` / `SharedTyping::check_one`
/// stalls on the coordinator thread (Rule 16).
struct DeferredVerifyMaker<'v> {
    verified: &'v crate::test_cache::VerifiedCache,
    shared: SharedAlloc<'static>,
    deferred: Option<crate::parallel_walk::NativeVerifyCandidate>,
}

impl blaze_ladder::body_ids::Make for DeferredVerifyMaker<'_> {
    type Error = RunError;
    type Grant = crate::run_ids::Runnable;

    fn make(&mut self, _grant: &Self::Grant, tabled: ItemKey, _name: &[u8], _entry: &mut AVec<'_, u8>) -> Result<(), Self::Error> {
        Err(RunError::OneBody {
            key: tabled,
            why: "unexpected synchronous make on coordinator during Walk::begin (engine_export.rs)",
        })
    }

    fn make_static(&mut self, _grant: &Self::Grant, item: ItemKey, _entry: &mut AVec<'_, u8>) -> Result<(), Self::Error> {
        Err(RunError::OneBody {
            key: item,
            why: "unexpected synchronous make_static on coordinator during Walk::begin (engine_export.rs)",
        })
    }

    fn make_thread_local(&mut self, _grant: &Self::Grant, item: ItemKey, _entry: &mut AVec<'_, u8>) -> Result<(), Self::Error> {
        Err(RunError::OneBody {
            key: item,
            why: "unexpected synchronous make_thread_local on coordinator during Walk::begin (engine_export.rs)",
        })
    }

    fn verify(&mut self, tabled: ItemKey, _name: &[u8], _entry: &[u8]) -> Result<Option<blaze_ladder::code_records::reads::Verdict>, Self::Error> {
        Err(RunError::OneBody {
            key: tabled,
            why: "unexpected unkeyed verify on coordinator during Walk::begin (engine_export.rs)",
        })
    }

    fn verify_keyed(
        &mut self,
        key: CodeKey,
        under: CodeKey,
        tabled: ItemKey,
        _name: &[u8],
        entry: &[u8],
    ) -> Result<Option<blaze_ladder::code_records::reads::Verdict>, Self::Error> {
        if self.verified.contains(key, under) {
            return Ok(Some(blaze_ladder::code_records::reads::Verdict::Holds));
        }
        let mut entry_bytes = Vec::with_capacity_in(entry.len(), self.shared);
        entry_bytes.extend_from_slice(entry);
        self.deferred = Some(crate::parallel_walk::NativeVerifyCandidate { key, under, entry_bytes });
        Ok(Some(blaze_ladder::code_records::reads::Verdict::Needs {
            kind: blaze_ladder::code_records::reads::ReadKind::Abi,
            item: tabled,
            unmade: tabled,
        }))
    }
}

/// O(1) `VerifiedCache`-only verifier used by `ExportWalkHost::finish_row` immediately after a
/// parallel worker confirmed `Verdict::Holds` and recorded `(key, under)` in `VerifiedCache`.
struct CachedOnlyVerifyMaker<'v> {
    verified: &'v crate::test_cache::VerifiedCache,
}

impl blaze_ladder::body_ids::Make for CachedOnlyVerifyMaker<'_> {
    type Error = RunError;
    type Grant = crate::run_ids::Runnable;

    fn make(&mut self, _grant: &Self::Grant, tabled: ItemKey, _name: &[u8], _entry: &mut AVec<'_, u8>) -> Result<(), Self::Error> {
        Err(RunError::OneBody {
            key: tabled,
            why: "unexpected make inside CachedOnlyVerifyMaker (engine_export.rs)",
        })
    }

    fn make_static(&mut self, _grant: &Self::Grant, item: ItemKey, _entry: &mut AVec<'_, u8>) -> Result<(), Self::Error> {
        Err(RunError::OneBody {
            key: item,
            why: "unexpected make_static inside CachedOnlyVerifyMaker (engine_export.rs)",
        })
    }

    fn make_thread_local(&mut self, _grant: &Self::Grant, item: ItemKey, _entry: &mut AVec<'_, u8>) -> Result<(), Self::Error> {
        Err(RunError::OneBody {
            key: item,
            why: "unexpected make_thread_local inside CachedOnlyVerifyMaker (engine_export.rs)",
        })
    }

    fn verify(&mut self, tabled: ItemKey, _name: &[u8], _entry: &[u8]) -> Result<Option<blaze_ladder::code_records::reads::Verdict>, Self::Error> {
        Err(RunError::OneBody {
            key: tabled,
            why: "unexpected unkeyed verify inside CachedOnlyVerifyMaker (engine_export.rs)",
        })
    }

    fn verify_keyed(
        &mut self,
        key: CodeKey,
        under: CodeKey,
        _tabled: ItemKey,
        _name: &[u8],
        _entry: &[u8],
    ) -> Result<Option<blaze_ladder::code_records::reads::Verdict>, Self::Error> {
        if self.verified.contains(key, under) {
            Ok(Some(blaze_ladder::code_records::reads::Verdict::Holds))
        } else {
            Ok(None)
        }
    }
}

/// Computes the input-complete `built_lir_cache_key` for `row` if its body check has non-empty reads.
fn compute_walk_built_lir_key(
    walk: &Walk<'_>,
    row: usize,
    content_key: CodeKey,
    ids: &crate::run_ids::RunIds<'_>,
    machine: ExportLtoMachine,
    producer_digest: [u8; 32],
) -> Option<[u8; 32]> {
    let tabled = walk.tabled(row);
    let body = ids.body_check(tabled)?;
    if body.reads.is_empty() {
        return None;
    }
    Some(built_lir_cache_key(
        producer_digest,
        machine,
        walk.symbol(row),
        content_key.0.0,
        body.key.0,
        body.reads,
    ))
}

/// Records `key` at `row_lir_keys[row]`, growing with `None` as needed.
#[inline]
fn set_row_lir_key(row_lir_keys: &mut Vec<Option<[u8; 32]>, SharedAlloc<'static>>, row: usize, key: [u8; 32]) {
    if row >= row_lir_keys.len() {
        row_lir_keys.resize(row.saturating_add(1), None);
    }
    if let Some(slot) = row_lir_keys.get_mut(row) {
        *slot = Some(key);
    }
}

/// Persists a keyed `BLZLIR02` payload into `Namespace::LOCAL` and registers its GC root class.
#[expect(clippy::too_many_arguments, reason = "persists walk-captured BLZLIR02 payload into Namespace::LOCAL with exact root class")]
fn persist_walk_built_lir_keyed<'a, D: blaze_core::Driver>(
    lent: &blaze_cas::plain::Lent<D, crate::store::plain_place::StoreAlloc>,
    key: [u8; 32],
    is_toolchain: bool,
    lir_bytes: &[u8],
    dep_typed_program: &mut AVec<'a, blaze_cas::Key>,
    dep_typed_toolchain: &mut AVec<'a, blaze_cas::Key>,
    frame: &Frame,
    heap: &'static blaze_own::Heap,
) -> Result<(), CliError> {
    let cas_key = blaze_cas::Key(blaze_ids::ContentId(key));
    if lent.uncommitted_bytes() > crate::store::plain_place::COMMIT_BYTES {
        lent.commit().map_err(|why| box_err(ExportCliError::KeepStore { class: "walk LTO LIR cache commit", why }, heap))?;
    }
    let ns = if is_toolchain && crate::store::TRUSTED_BUILDER {
        blaze_cas::plain::Namespace::PUBLIC
    } else {
        blaze_cas::plain::Namespace::LOCAL
    };
    lent.put(
        &cas_key,
        ns,
        blaze_keyed::kind::ReservedTag::Code.tag(),
        lir_bytes,
    )
    .map_err(|why| box_err(ExportCliError::KeepStore { class: "walk LTO LIR cache", why }, heap))?;
    if is_toolchain {
        dep_typed_toolchain.push(cas_key);
    } else {
        dep_typed_program.push(cas_key);
    }
    Ok(())
}

/// Retains a walk-captured `BLZLIR02` payload in `in_mem_lir` for zero-copy immediate `export_lto_all`
/// consumption (spilling to `lent` only if the bounded 512 MiB slab is full) and records its
/// precomputed key in `row_lir_keys`. Returns `Ok(true)` when the payload spilled to `lent`.
#[expect(clippy::too_many_arguments, reason = "routes walk-captured BLZLIR02 payload into bounded RAM slab with spill-to-CAS")]
fn retain_walk_built_lir<'a, D: blaze_core::Driver>(
    lent: &blaze_cas::plain::Lent<D, crate::store::plain_place::StoreAlloc>,
    in_mem_lir: &mut InMemLirSlab,
    row_lir_keys: &mut Vec<Option<[u8; 32]>, SharedAlloc<'static>>,
    walk: &Walk<'_>,
    row: usize,
    content_key: CodeKey,
    precomputed_lir_key: Option<[u8; 32]>,
    lir_bytes: Vec<u8, SharedAlloc<'static>>,
    ids: &crate::run_ids::RunIds<'_>,
    machine: ExportLtoMachine,
    producer_digest: [u8; 32],
    dep_typed_program: &mut AVec<'a, blaze_cas::Key>,
    dep_typed_toolchain: &mut AVec<'a, blaze_cas::Key>,
    frame: &Frame,
    heap: &'static blaze_own::Heap,
) -> Result<bool, CliError> {
    let Some(key) = precomputed_lir_key
        .or_else(|| compute_walk_built_lir_key(walk, row, content_key, ids, machine, producer_digest))
    else {
        return Ok(false);
    };
    set_row_lir_key(row_lir_keys, row, key);
    let is_toolchain = ids.grain(walk.tabled(row)) == Some(crate::run_ids::Grain::Toolchain);
    if let Some(overflow) = in_mem_lir.insert(key, is_toolchain, lir_bytes) {
        persist_walk_built_lir_keyed(
            lent,
            key,
            is_toolchain,
            overflow.as_slice(),
            dep_typed_program,
            dep_typed_toolchain,
            frame,
            heap,
        )?;
        return Ok(true);
    }
    Ok(false)
}

/// Steps one walk row serially using [`Walk::begin_from_cached_edges`] for `O(deg)` cached
/// frontier expansion (zero `CodeStore::get` / zero `verify_keyed`), falling through to
/// `Order::make` + [`Walk::finish`] only on cache miss or stale reads (Rule 30).
#[expect(clippy::too_many_arguments, reason = "steps one walk row serially with WalkEdgeCache and reusable made buffer")]
fn step_row_serial_with_edges<'a, M: blaze_ladder::body_ids::Make>(
    walk: &mut Walk<'a>,
    row: usize,
    ids: &dyn blaze_ladder::body_ids::BodyIds,
    store: &mut dyn blaze_ladder::code_records::CodeStore,
    builder: &blaze_ladder::code_records::Builder,
    verify_maker: &mut M,
    proof: &M::Grant,
    edge_cache: &WalkEdgeCache<'_>,
    most: usize,
    scratch: &mut Scratch<'a>,
    made_buf: &mut AVec<'_, u8>,
) -> Result<(Stepped, bool), blaze_ladder::body_ids::WalkError<M::Error>> {
    made_buf.clear();
    let hits_before = walk.edge_cache_hits();
    let begun = match walk.begin_from_cached_edges(
        row,
        ids,
        store,
        builder,
        &builder.producer,
        verify_maker,
        &body_ids::EntryForm,
        edge_cache,
        most,
        scratch,
    )? {
        blaze_ladder::body_ids::Begun::Stepped(one) => Ok(one.stepped),
        blaze_ladder::body_ids::Begun::Make(pend) => Err(pend),
    };
    let pend = match begun {
        Ok(stepped) => return Ok((stepped, walk.edge_cache_hits() > hits_before)),
        Err(pend) => pend,
    };
    if let Err(why) = pend.order().make(verify_maker, proof, walk.name(row), made_buf) {
        let _ = walk.abandon::<M::Error>(pend);
        return Err(why);
    }
    let one = walk.finish(
        pend,
        made_buf.as_slice(),
        ids,
        store,
        &body_ids::EntryForm,
        most,
        scratch,
    )?;
    Ok((one.stepped, false))
}

/// Bounded periodic CAS flusher for `walk_remaining_parallel` (Rules 3, 18).
///
/// Tracks staged `CodeRecord` and spilled `BLZLIR02` puts in `unflushed_puts` and commits `Lent`
/// every `batch` puts (and on walk exit). Committing `Lent` on the coordinator thread is safe
/// while parallel workers hold `StoreSnapshot`: `Snapshot` owns cloned `Arc`-backed segment
/// mappings and `ArenaView`s, while `Lent::commit` appends immutable segments and keeps any
/// lent arena alive.
struct ExportPutFlusher {
    batch: usize,
    unflushed_puts: usize,
}

impl ExportPutFlusher {
    const fn new(batch: usize) -> Self {
        Self { batch: if batch == 0 { 1 } else { batch }, unflushed_puts: 0 }
    }

    /// Records `added` newly staged puts and commits `lent` once `unflushed_puts >= self.batch`.
    /// Returns `Ok(true)` when a `lent.commit()` was performed, `Ok(false)` otherwise.
    fn record_and_maybe_flush<D: blaze_core::Driver>(
        &mut self,
        added: usize,
        lent: &blaze_cas::plain::Lent<D, crate::store::plain_place::StoreAlloc>,
    ) -> Result<bool, blaze_cas::plain::LentError> {
        self.unflushed_puts = self.unflushed_puts.saturating_add(added);
        if self.unflushed_puts < self.batch {
            return Ok(false);
        }
        self.flush(lent)
    }

    /// Commits any staged puts in `lent` when `unflushed_puts > 0` and resets `unflushed_puts`.
    /// Returns `Ok(true)` when a `lent.commit()` was performed, `Ok(false)` otherwise.
    fn flush<D: blaze_core::Driver>(
        &mut self,
        lent: &blaze_cas::plain::Lent<D, crate::store::plain_place::StoreAlloc>,
    ) -> Result<bool, blaze_cas::plain::LentError> {
        if self.unflushed_puts == 0 {
            return Ok(false);
        }
        let committed = if lent.needs_commit() {
            lent.commit()?;
            true
        } else {
            false
        };
        self.unflushed_puts = 0;
        Ok(committed)
    }
}

/// Finishes walking the remaining rows of `walk` (`*next_row..`) using `worker_count` parallel
/// codegen workers on `cx.scope()`, delegating scheduling, epoch budgets, panic isolation, and
/// live per-item progress to [`crate::parallel_walk::run_native_walk`] (Rule 30).
#[expect(clippy::too_many_arguments, reason = "parallel reachability walk borrows every phase state directly")]
fn walk_remaining_parallel<'a, 'f, 'p, 'n, 'uh, D: blaze_core::Driver>(
    cx: &Cx,
    clock: &bstd::clock::Clock,
    root: &bstd::fs::Dir<bstd::fs::ReadWrite>,
    crates: run_names::RunCrates<'_>,
    sync_typed: crate::engine_body_record::SyncTypedFrom<'_>,
    dep_bzir_pool: &DepBodyIrPool,
    shared_front: &SharedLazyFrontHandle,
    procs: &dyn crate::job_texts::ProcsByNeed<'p>,
    list: &blaze_world::crate_list::CrateList<'_>,
    ids: &crate::run_ids::RunIds<'_>,
    builder: &blaze_ladder::code_records::Builder,
    maker_entry: Option<ItemKey>,
    maker_start: blaze_ladder::run::special::MakerStart,
    worker_count: usize,
    root_count: usize,
    walk: &mut Walk<'a>,
    next_row: &mut usize,
    lent: &blaze_cas::plain::Lent<D, crate::store::plain_place::StoreAlloc>,
    codes: &mut HomeCodeStore<'_, D>,
    in_mem_lir: &mut InMemLirSlab,
    row_lir_keys: &mut Vec<Option<[u8; 32]>, SharedAlloc<'static>>,
    pending_typed_batches: &mut Vec<crate::engine_body_record::WorkerTypedBatch, SharedAlloc<'static>>,
    pending_body_ir_puts: &mut Vec<crate::parallel_walk::NativeDepBodyIr, SharedAlloc<'static>>,
    dep_typed_program: &mut AVec<'a, blaze_cas::Key>,
    dep_typed_toolchain: &mut AVec<'a, blaze_cas::Key>,
    maker: &mut Maker<'n, crate::run_ids::Runnable, SharedTyping<crate::engine_body_record::StoreTyped<'n>>>,
    unified: &mut ExportUnifiedState<'uh, 'n>,
    verified: &mut crate::test_cache::VerifiedCache,
    edge_recorder: &mut WalkEdgeRecorder<'a>,
    scratch: &mut Scratch<'a>,
    outcomes: &mut AVec<'a, RowOutcome>,
    compiled: &mut usize,
    cached: &mut usize,
    unkeyed: &mut usize,
    stubs: &mut usize,
    top_stats: Option<&mut CompileTopStats>,
    lto_lir_capture: Option<(ExportLtoMachine, [u8; 32], EmitMode)>,
    watch: &dyn blaze_screen::Watch,
    bin_label: &str,
    row_scratch: &mut Frame,
    frame: &'f Frame,
    heap: &'static blaze_own::Heap,
) -> Result<(), CliError> {
    let lto_lir_mode = lto_lir_capture.map(|(m, _, mode)| (m, mode));
    let collect_sizes = top_stats.is_some();
    let start_row = *next_row;
    let factory = ExportWorkerFactory::new(
        cx,
        clock,
        root,
        crates,
        sync_typed,
        Some(dep_bzir_pool),
        procs,
        builder,
        maker_entry,
        maker_start,
        lto_lir_mode,
        worker_count,
        heap,
    );

    struct ExportWalkHost<'h, 'a, 'f, 'n, 'uh, 'c, 'i, 'l, D: blaze_core::Driver> {
        start_row: usize,
        root_count: usize,
        used_parallel: bool,
        snapshot: &'h crate::store::StoreSnapshot,
        dep_bzir_pool: &'h DepBodyIrPool,
        shared_front: &'h SharedLazyFrontHandle,
        list: &'h blaze_world::crate_list::CrateList<'l>,
        ids: &'h crate::run_ids::RunIds<'i>,
        builder: &'h blaze_ladder::code_records::Builder,
        walk: &'h mut Walk<'a>,
        lent: &'h blaze_cas::plain::Lent<D, crate::store::plain_place::StoreAlloc>,
        codes: &'h mut HomeCodeStore<'c, D>,
        in_mem_lir: &'h mut InMemLirSlab,
        row_lir_keys: &'h mut Vec<Option<[u8; 32]>, SharedAlloc<'static>>,
        pending_typed_batches: &'h mut Vec<crate::engine_body_record::WorkerTypedBatch, SharedAlloc<'static>>,
        pending_body_ir_puts: &'h mut Vec<crate::parallel_walk::NativeDepBodyIr, SharedAlloc<'static>>,
        dep_typed_program: &'h mut AVec<'a, blaze_cas::Key>,
        dep_typed_toolchain: &'h mut AVec<'a, blaze_cas::Key>,
        maker: &'h mut Maker<'n, crate::run_ids::Runnable, SharedTyping<crate::engine_body_record::StoreTyped<'n>>>,
        unified: &'h mut ExportUnifiedState<'uh, 'n>,
        verified: &'h mut crate::test_cache::VerifiedCache,
        edge_recorder: &'h mut WalkEdgeRecorder<'a>,
        scratch: &'h mut Scratch<'a>,
        made_buf: AVec<'static, u8>,
        outcomes: &'h mut AVec<'a, RowOutcome>,
        par_outcomes: AVec<'static, Option<RowOutcome>>,
        pending_rows: AVec<'static, Option<blaze_ladder::body_ids::Pending>>,
        compiled: &'h mut usize,
        cached: &'h mut usize,
        unkeyed: &'h mut usize,
        stubs: &'h mut usize,
        top_stats: Option<&'h mut CompileTopStats>,
        lto_lir_capture: Option<(ExportLtoMachine, [u8; 32], EmitMode)>,
        put_flusher: ExportPutFlusher,
        store_failed: bool,
        row_scratch: &'h mut Frame,
        frame: &'f Frame,
        heap: &'static blaze_own::Heap,
    }

    impl<D: blaze_core::Driver> ExportWalkHost<'_, '_, '_, '_, '_, '_, '_, '_, D> {
        fn record_staged_puts(&mut self, added: usize) -> Result<(), CliError> {
            match self.put_flusher.record_and_maybe_flush(added, self.lent) {
                Ok(committed) => {
                    if committed {
                        self.codes.commits = self.codes.commits.saturating_add(1);
                    }
                    Ok(())
                }
                Err(why) => {
                    self.store_failed = true;
                    Err(box_err(
                        ExportCliError::KeepStore { class: "periodic export walk store commit", why },
                        self.heap,
                    ))
                }
            }
        }

        fn flush_staged_puts(&mut self) -> Result<(), CliError> {
            match self.put_flusher.flush(self.lent) {
                Ok(committed) => {
                    if committed {
                        self.codes.commits = self.codes.commits.saturating_add(1);
                    }
                    Ok(())
                }
                Err(why) => {
                    self.store_failed = true;
                    Err(box_err(
                        ExportCliError::KeepStore { class: "export walk closing store commit", why },
                        self.heap,
                    ))
                }
            }
        }
    }

    impl<D: blaze_core::Driver> crate::parallel_walk::NativeWalkHost<crate::run_ids::Runnable, crate::engine_body_record::WorkerTypedBatch>
        for ExportWalkHost<'_, '_, '_, '_, '_, '_, '_, '_, D>
    {
        type Error = CliError;

        fn total_rows(&self) -> usize {
            self.walk.len()
        }

        fn done_rows(&self) -> usize {
            (*self.compiled)
                .saturating_add(*self.cached)
                .saturating_add(*self.unkeyed)
                .saturating_add(*self.stubs)
        }

        fn run_serial_row(&mut self, row: usize) -> Result<(), CliError> {
            let tabled = self.walk.tabled(row);
            let symbol = self.walk.symbol(row);
            let kind = self.walk.kind(row);
            let proof = self.ids.runnable(tabled).map_err(|why| {
                let krate = crate_of_item(self.list, tabled, self.heap.alloc());
                box_err(
                    ExportCliError::NotChecked {
                        krate,
                        function: tabled,
                        symbol: symbol.0,
                        row,
                        reached: self.walk.len(),
                        compiled: *self.compiled,
                        cached: *self.cached,
                        why,
                    },
                    self.heap,
                )
            })?;
            let enclosers = crate::test_drive::suite_cache::local_enclosers_of(self.walk, row, tabled);
            let mut verify_maker = LazyVerifyMaker {
                maker: self.maker,
                shared: self.shared_front,
                enclosers: &enclosers,
                ids: self.ids,
                verified: self.verified,
                unified: Some(self.unified),
                prepared: false,
                uncached_verifies: 0,
                last_verified_closed: None,
            };
            let accept_lir_stubs = matches!(self.lto_lir_capture, Some((_, _, EmitMode::LirOnly)));
            let mut store = LirOnlyCodeStore::new(self.codes, accept_lir_stubs);
            let step = step_row_serial_with_edges(
                self.walk,
                row,
                self.ids,
                &mut store,
                self.builder,
                &mut verify_maker,
                &proof,
                &self.edge_recorder.prev,
                MOST_WALKED,
                self.scratch,
                &mut self.made_buf,
            );
            let verified_closed = verify_maker.last_verified_closed;
            drop(verify_maker);
            drop(store);
            match step {
                Ok((Stepped::Found(key), was_edge_hit)) => {
                    *self.cached += 1;
                    let outcome = if was_edge_hit {
                        RowOutcome::Keyed(key)
                    } else {
                        found_outcome(self.codes, key)
                    };
                    self.edge_recorder.record_row(
                        self.walk,
                        row,
                        key,
                        was_edge_hit,
                        verified_closed,
                        self.ids,
                        self.row_scratch,
                        self.frame,
                        self.heap,
                    )?;
                    self.outcomes.push(outcome);
                }
                Ok((Stepped::Made(key), _)) => {
                    *self.compiled += 1;
                    if let Some(hit_key) = self.unified.take_hit_program_bzir() {
                        self.dep_typed_program.push(hit_key);
                    }
                    if kind == RowKind::Instance
                        && let Some((ir_key, class)) = self.ids.lookup().dep_body_ir_key(tabled)
                    {
                        if self.snapshot.get(blaze_drive::Key(ir_key.0)).ok().flatten().is_some() {
                            if matches!(class, blaze_ladder::code_records::CodeClass::Program) {
                                self.dep_typed_program.push(ir_key);
                            }
                        } else if self.dep_bzir_pool.try_claim(tabled)
                            && let Some(bytes) = self.maker.encode_bzir01_in(tabled, self.heap.shared())
                        {
                            self.dep_bzir_pool.insert_bytes(tabled, bytes.as_slice());
                            self.pending_body_ir_puts.push(crate::parallel_walk::NativeDepBodyIr {
                                key: ir_key,
                                class,
                                bytes,
                            });
                        }
                    }
                    let made_bytes = self.made_buf.as_slice();
                    let is_stub = made_bytes.starts_with(LIR_STUB_MAGIC);
                    let is_closed = record_verified_made(
                        self.verified,
                        symbol,
                        tabled,
                        self.walk.name(row),
                        made_bytes,
                        key,
                        self.ids,
                        self.builder,
                        self.row_scratch,
                    );
                    self.edge_recorder.record_row(
                        self.walk,
                        row,
                        key,
                        false,
                        is_closed,
                        self.ids,
                        self.row_scratch,
                        self.frame,
                        self.heap,
                    )?;
                    let mut staged_puts = 1usize;
                    if let (Some((machine, producer_digest, _)), Some(lir)) = (
                        self.lto_lir_capture,
                        self.unified.take_captured_lir().or_else(|| self.maker.take_captured_lir()),
                    ) {
                        let spilled_lir = match retain_walk_built_lir(
                            self.lent,
                            self.in_mem_lir,
                            self.row_lir_keys,
                            self.walk,
                            row,
                            key,
                            None,
                            lir,
                            self.ids,
                            machine,
                            producer_digest,
                            self.dep_typed_program,
                            self.dep_typed_toolchain,
                            self.frame,
                            self.heap,
                        ) {
                            Ok(spilled) => spilled,
                            Err(err) => {
                                self.store_failed = true;
                                return Err(err);
                            }
                        };
                        if spilled_lir {
                            staged_puts += 1;
                        }
                    }
                    self.record_staged_puts(staged_puts)?;
                    if let Some(top) = self.top_stats.as_deref_mut()
                        && let Some(sizes) = self.maker.take_last_make()
                    {
                        top.record_sizes(&sizes);
                    }
                    if is_stub {
                        self.outcomes.push(RowOutcome::LirStubKeyed(key));
                    } else {
                        self.outcomes.push(RowOutcome::Keyed(key));
                    }
                }
                Ok((Stepped::Unkeyed(_), _)) => {
                    *self.unkeyed += 1;
                    if let Some(top) = self.top_stats.as_deref_mut()
                        && let Some(sizes) = self.maker.take_last_make()
                    {
                        top.record_sizes(&sizes);
                    }
                    let made_bytes = self.made_buf.as_slice();
                    let is_stub = made_bytes.starts_with(LIR_STUB_MAGIC);
                    let mut copied: Vec<u8, SharedAlloc<'static>> = Vec::with_capacity_in(made_bytes.len(), self.heap.shared());
                    copied.extend_from_slice(made_bytes);
                    if is_stub {
                        self.outcomes.push(RowOutcome::LirStub { stub: copied });
                    } else {
                        self.outcomes.push(RowOutcome::Unkeyed(copied));
                    }
                }
                Err(why) if row >= self.root_count && kind == RowKind::Instance && why.scope() == blaze_ladder::scope::Scope::One => {
                    let stub_bytes = make_unbuilt_stub_record(
                        symbol,
                        format_args!("blaze build: called unbuilt function: {why}"),
                        self.row_scratch,
                        self.heap,
                    )
                    .map_err(|e| box_err(e, self.heap))?;
                    *self.stubs += 1;
                    self.outcomes.push(RowOutcome::UnbuiltStub(stub_bytes));
                }
                Err(why) => {
                    if matches!(why, blaze_ladder::body_ids::WalkError::Store(_)) {
                        self.store_failed = true;
                    }
                    return Err(box_err(
                        ExportCliError::Walk {
                            symbol: symbol.0,
                            shown: owned_fmt(format_args!("{why}"), self.frame, self.heap.alloc()),
                        },
                        self.heap,
                    ));
                }
            }
            Ok(())
        }

        fn begin_row(&mut self, row: usize) -> Result<crate::parallel_walk::NativeBegin<crate::run_ids::Runnable>, CliError> {
            self.used_parallel = true;
            let need_len = self.walk.len().saturating_sub(self.start_row);
            while self.par_outcomes.len() < need_len {
                self.par_outcomes.push(None);
            }
            while self.pending_rows.len() < need_len {
                self.pending_rows.push(None);
            }
            let rel = row.saturating_sub(self.start_row);
            let tabled = self.walk.tabled(row);
            let symbol = self.walk.symbol(row);
            let kind = self.walk.kind(row);
            let proof = self.ids.runnable(tabled).map_err(|why| {
                let krate = crate_of_item(self.list, tabled, self.heap.alloc());
                box_err(
                    ExportCliError::NotChecked {
                        krate,
                        function: tabled,
                        symbol: symbol.0,
                        row,
                        reached: self.walk.len(),
                        compiled: *self.compiled,
                        cached: *self.cached,
                        why,
                    },
                    self.heap,
                )
            })?;
            let enclosers = crate::test_drive::suite_cache::local_enclosers_of(self.walk, row, tabled);
            let mut verify_maker = DeferredVerifyMaker {
                verified: self.verified,
                shared: self.heap.shared(),
                deferred: None,
            };
            let accept_lir_stubs = matches!(self.lto_lir_capture, Some((_, _, EmitMode::LirOnly)));
            let hits_before = self.walk.edge_cache_hits();
            let mut store = LirOnlyCodeStore::new(self.codes, accept_lir_stubs);
            let begun = self
                .walk
                .begin_from_cached_edges(
                    row,
                    self.ids,
                    &mut store,
                    self.builder,
                    &self.builder.producer,
                    &mut verify_maker,
                    &body_ids::EntryForm,
                    &self.edge_recorder.prev,
                    MOST_WALKED,
                    self.scratch,
                )
                .map(|b| match b {
                    blaze_ladder::body_ids::Begun::Stepped(one) => Ok(one.stepped),
                    blaze_ladder::body_ids::Begun::Make(pend) => Err(pend),
                });
            drop(store);
            match begun {
                Ok(Ok(stepped)) => {
                    let was_edge_hit = self.walk.edge_cache_hits() > hits_before;
                    match stepped {
                        Stepped::Found(key) => {
                            *self.cached += 1;
                            let outcome = if was_edge_hit {
                                RowOutcome::Keyed(key)
                            } else {
                                found_outcome(self.codes, key)
                            };
                            self.edge_recorder.record_row(
                                self.walk,
                                row,
                                key,
                                was_edge_hit,
                                None,
                                self.ids,
                                self.row_scratch,
                                self.frame,
                                self.heap,
                            )?;
                            if let Some(slot) = self.par_outcomes.get_mut(rel) {
                                *slot = Some(outcome);
                            }
                        }
                        Stepped::Made(key) => {
                            *self.compiled += 1;
                            let made_bytes = self.scratch.made();
                            let is_stub = made_bytes.starts_with(LIR_STUB_MAGIC);
                            let is_closed = record_verified_made(
                                self.verified,
                                symbol,
                                tabled,
                                self.walk.name(row),
                                made_bytes,
                                key,
                                self.ids,
                                self.builder,
                                self.row_scratch,
                            );
                            self.edge_recorder.record_row(
                                self.walk,
                                row,
                                key,
                                false,
                                is_closed,
                                self.ids,
                                self.row_scratch,
                                self.frame,
                                self.heap,
                            )?;
                            let outcome = if is_stub {
                                RowOutcome::LirStubKeyed(key)
                            } else {
                                RowOutcome::Keyed(key)
                            };
                            if let Some(slot) = self.par_outcomes.get_mut(rel) {
                                *slot = Some(outcome);
                            }
                            self.record_staged_puts(1)?;
                        }
                        Stepped::Unkeyed(_) => {
                            *self.unkeyed += 1;
                            let made_bytes = self.scratch.made();
                            let is_stub = made_bytes.starts_with(LIR_STUB_MAGIC);
                            let mut copied: Vec<u8, SharedAlloc<'static>> = Vec::with_capacity_in(made_bytes.len(), self.heap.shared());
                            copied.extend_from_slice(made_bytes);
                            let outcome = if is_stub {
                                RowOutcome::LirStub { stub: copied }
                            } else {
                                RowOutcome::Unkeyed(copied)
                            };
                            if let Some(slot) = self.par_outcomes.get_mut(rel) {
                                *slot = Some(outcome);
                            }
                        }
                    }
                    Ok(crate::parallel_walk::NativeBegin::Done)
                }
                Ok(Err(pend)) => {
                    let verify_candidate = verify_maker.deferred.take();
                    let name_slice = self.walk.name(row);
                    let mut name = Vec::with_capacity_in(name_slice.len(), self.heap.shared());
                    name.extend_from_slice(name_slice);
                    let lir_key_spec = self.lto_lir_capture.and_then(|(machine, producer_digest, _)| {
                        let body = self.ids.body_check(tabled)?;
                        if body.reads.is_empty() {
                            return None;
                        }
                        let mut reads = Vec::with_capacity_in(body.reads.len(), self.heap.shared());
                        reads.extend_from_slice(body.reads);
                        Some(crate::parallel_walk::NativeLirKeySpec {
                            producer_digest,
                            machine,
                            symbol: symbol.0,
                            body_key: body.key.0,
                            reads,
                        })
                    });
                    let job = crate::parallel_walk::NativeJob {
                        row,
                        tabled,
                        order: pend.order(),
                        proof,
                        name,
                        enclosers,
                        lir_key_spec,
                        verify_candidate,
                    };
                    if let Some(slot) = self.pending_rows.get_mut(rel) {
                        *slot = Some(pend);
                    }
                    Ok(crate::parallel_walk::NativeBegin::Dispatch(job))
                }
                Err(why) if row >= self.root_count && kind == RowKind::Instance && why.scope() == blaze_ladder::scope::Scope::One => {
                    let stub_bytes = make_unbuilt_stub_record(
                        symbol,
                        format_args!("blaze build: called unbuilt function: {why}"),
                        self.row_scratch,
                        self.heap,
                    )
                    .map_err(|e| box_err(e, self.heap))?;
                    *self.stubs += 1;
                    if let Some(slot) = self.par_outcomes.get_mut(rel) {
                        *slot = Some(RowOutcome::UnbuiltStub(stub_bytes));
                    }
                    Ok(crate::parallel_walk::NativeBegin::Done)
                }
                Err(why) => {
                    if matches!(why, blaze_ladder::body_ids::WalkError::Store(_)) {
                        self.store_failed = true;
                    }
                    Err(box_err(
                        ExportCliError::Walk {
                            symbol: symbol.0,
                            shown: owned_fmt(format_args!("{why}"), self.frame, self.heap.alloc()),
                        },
                        self.heap,
                    ))
                }
            }
        }

        fn finish_row(
            &mut self,
            done: crate::parallel_walk::NativeWorkerResult<crate::engine_body_record::WorkerTypedBatch>,
        ) -> Result<(), CliError> {
            // Buffer worker dep/toolchain `Typed` and `BZIR01` batches for a single deduplicated
            // post-walk flush so the walk coordinator performs zero synchronous CAS writes.
            if let Some(batch) = done.pending {
                self.pending_typed_batches.push(batch);
            }
            if let Some(ir_put) = done.dep_body_ir {
                self.pending_body_ir_puts.push(ir_put);
            }
            if let (Some(top), Some(sizes)) = (self.top_stats.as_deref_mut(), done.sizes.as_ref()) {
                top.record_sizes(sizes);
            }
            let row = done.row;
            let rel = row.saturating_sub(self.start_row);
            let pend = self.pending_rows.get_mut(rel).and_then(Option::take).ok_or_else(|| {
                box_err(
                    ExportCliError::Walk {
                        symbol: self.walk.symbol(row).0,
                        shown: owned_fmt(
                            format_args!("duplicate or unknown worker completion for row {row}"),
                            self.frame,
                            self.heap.alloc(),
                        ),
                    },
                    self.heap,
                )
            })?;
            let symbol = self.walk.symbol(row);
            let kind = self.walk.kind(row);
            match done.result {
                Ok(crate::parallel_walk::NativeWorkerSuccess::VerifiedHit { key, under }) => {
                    let entry_bytes = match blaze_ladder::code_records::CodeStore::get(self.codes, under) {
                        Ok(Some(bytes)) => bytes,
                        Ok(None) => return Err(box_err(ExportCliError::MissingEntry { symbol: symbol.0 }, self.heap)),
                        Err(why) => {
                            self.store_failed = true;
                            return Err(box_err(
                                ExportCliError::Store {
                                    symbol: symbol.0,
                                    shown: owned_fmt(format_args!("{why}"), self.frame, self.heap.alloc()),
                                },
                                self.heap,
                            ));
                        }
                    };
                    let is_closed = record_verified_any(
                        self.verified,
                        key,
                        under,
                        self.walk.tabled(row),
                        self.walk.name(row),
                        entry_bytes,
                        self.ids,
                    );
                    self.walk.abandon::<RunError>(pend).map_err(|why| {
                        box_err(
                            ExportCliError::Walk {
                                symbol: symbol.0,
                                shown: owned_fmt(format_args!("{why}"), self.frame, self.heap.alloc()),
                            },
                            self.heap,
                        )
                    })?;
                    let accept_lir_stubs = matches!(self.lto_lir_capture, Some((_, _, EmitMode::LirOnly)));
                    let mut store = LirOnlyCodeStore::new(self.codes, accept_lir_stubs);
                    let mut cached_only = CachedOnlyVerifyMaker { verified: self.verified };
                    let begun_res = self.walk.begin(
                        row,
                        self.ids,
                        &mut store,
                        self.builder,
                        &self.builder.producer,
                        &mut cached_only,
                        &body_ids::EntryForm,
                        MOST_WALKED,
                        self.scratch,
                    );
                    drop(store);
                    let begun = match begun_res {
                        Ok(blaze_ladder::body_ids::Begun::Stepped(one)) => Ok(one.stepped),
                        Ok(blaze_ladder::body_ids::Begun::Make(_)) => Err(()),
                        Err(why) => {
                            if matches!(why, blaze_ladder::body_ids::WalkError::Store(_)) {
                                self.store_failed = true;
                            }
                            return Err(box_err(
                                ExportCliError::Walk {
                                    symbol: symbol.0,
                                    shown: owned_fmt(format_args!("{why}"), self.frame, self.heap.alloc()),
                                },
                                self.heap,
                            ));
                        }
                    };
                    match begun {
                        Ok(Stepped::Found(found_key)) => {
                            *self.cached += 1;
                            self.edge_recorder.record_row(
                                self.walk,
                                row,
                                found_key,
                                false,
                                Some(is_closed),
                                self.ids,
                                self.row_scratch,
                                self.frame,
                                self.heap,
                            )?;
                            if let Some(slot) = self.par_outcomes.get_mut(rel) {
                                *slot = Some(found_outcome(self.codes, found_key));
                            }
                        }
                        Ok(other) => {
                            return Err(box_err(
                                ExportCliError::Walk {
                                    symbol: symbol.0,
                                    shown: owned_fmt(
                                        format_args!("expected Found after worker VerifiedHit, got {other:?}"),
                                        self.frame,
                                        self.heap.alloc(),
                                    ),
                                },
                                self.heap,
                            ));
                        }
                        Err(()) => {
                            return Err(box_err(
                                ExportCliError::Walk {
                                    symbol: symbol.0,
                                    shown: owned_fmt(
                                        format_args!("cached entry vanished between worker verify and finish_row for row {row}"),
                                        self.frame,
                                        self.heap.alloc(),
                                    ),
                                },
                                self.heap,
                            ));
                        }
                    }
                }
                Ok(crate::parallel_walk::NativeWorkerSuccess::Made(entry_bytes)) => {
                    let is_stub = entry_bytes.as_slice().starts_with(LIR_STUB_MAGIC);
                    let instance_key = pend.key();
                    let accept_lir_stubs = matches!(self.lto_lir_capture, Some((_, _, EmitMode::LirOnly)));
                    let mut store = LirOnlyCodeStore::new(self.codes, accept_lir_stubs);
                    let finish_res = self.walk.finish::<RunError>(
                        pend,
                        entry_bytes.as_slice(),
                        self.ids,
                        &mut store,
                        &body_ids::EntryForm,
                        MOST_WALKED,
                        self.scratch,
                    );
                    drop(store);
                    let stepped = match finish_res {
                        Ok(one) => one.stepped,
                        Err(why) => {
                            if matches!(why, blaze_ladder::body_ids::WalkError::Store(_)) {
                                self.store_failed = true;
                            }
                            return Err(box_err(
                                ExportCliError::Walk {
                                    symbol: symbol.0,
                                    shown: owned_fmt(format_args!("{why}"), self.frame, self.heap.alloc()),
                                },
                                self.heap,
                            ));
                        }
                    };
                    let outcome = match stepped {
                        Stepped::Found(key) => {
                            *self.cached += 1;
                            self.edge_recorder.record_row(
                                self.walk,
                                row,
                                key,
                                false,
                                None,
                                self.ids,
                                self.row_scratch,
                                self.frame,
                                self.heap,
                            )?;
                            found_outcome(self.codes, key)
                        }
                        Stepped::Made(key) => {
                            *self.compiled += 1;
                            let is_closed = if let Some(ik) = instance_key {
                                Some(record_verified_any(
                                    self.verified,
                                    ik,
                                    key,
                                    self.walk.tabled(row),
                                    self.walk.name(row),
                                    entry_bytes.as_slice(),
                                    self.ids,
                                ))
                            } else {
                                record_verified_made(
                                    self.verified,
                                    symbol,
                                    self.walk.tabled(row),
                                    self.walk.name(row),
                                    entry_bytes.as_slice(),
                                    key,
                                    self.ids,
                                    self.builder,
                                    self.row_scratch,
                                )
                            };
                            self.edge_recorder.record_row(
                                self.walk,
                                row,
                                key,
                                false,
                                is_closed,
                                self.ids,
                                self.row_scratch,
                                self.frame,
                                self.heap,
                            )?;
                            let mut staged_puts = 1usize;
                            if let (Some((machine, producer_digest, _)), Some(lir_vec)) =
                                (self.lto_lir_capture, done.lir_bytes)
                            {
                                let spilled_lir = match retain_walk_built_lir(
                                    self.lent,
                                    self.in_mem_lir,
                                    self.row_lir_keys,
                                    self.walk,
                                    row,
                                    key,
                                    done.built_lir_key,
                                    lir_vec,
                                    self.ids,
                                    machine,
                                    producer_digest,
                                    self.dep_typed_program,
                                    self.dep_typed_toolchain,
                                    self.frame,
                                    self.heap,
                                ) {
                                    Ok(spilled) => spilled,
                                    Err(err) => {
                                        self.store_failed = true;
                                        return Err(err);
                                    }
                                };
                                if spilled_lir {
                                    staged_puts += 1;
                                }
                            }
                            self.record_staged_puts(staged_puts)?;
                            if is_stub {
                                RowOutcome::LirStubKeyed(key)
                            } else {
                                RowOutcome::Keyed(key)
                            }
                        }
                        Stepped::Unkeyed(_) => {
                            *self.unkeyed += 1;
                            let mut copied: Vec<u8, SharedAlloc<'static>> = Vec::with_capacity_in(entry_bytes.len(), self.heap.shared());
                            copied.extend_from_slice(entry_bytes.as_slice());
                            if is_stub {
                                RowOutcome::LirStub { stub: copied }
                            } else {
                                RowOutcome::Unkeyed(copied)
                            }
                        }
                    };
                    if let Some(slot) = self.par_outcomes.get_mut(rel) {
                        *slot = Some(outcome);
                    }
                }
                Err(crate::parallel_walk::NativeWorkerErr::ScopeOne(why_str))
                    if row >= self.root_count && kind == RowKind::Instance =>
                {
                    let _ = self.walk.abandon::<RunError>(pend);
                    let stub_bytes = make_unbuilt_stub_record(
                        symbol,
                        format_args!("blaze build: called unbuilt function: {}", why_str.as_str()),
                        self.row_scratch,
                        self.heap,
                    )
                    .map_err(|e| box_err(e, self.heap))?;
                    *self.stubs += 1;
                    if let Some(slot) = self.par_outcomes.get_mut(rel) {
                        *slot = Some(RowOutcome::UnbuiltStub(stub_bytes));
                    }
                }
                Err(
                    crate::parallel_walk::NativeWorkerErr::ScopeOne(why_str)
                    | crate::parallel_walk::NativeWorkerErr::Fatal(why_str),
                ) => {
                    let _ = self.walk.abandon::<RunError>(pend);
                    return Err(box_err(
                        ExportCliError::Walk {
                            symbol: symbol.0,
                            shown: owned_fmt(format_args!("{}", why_str.as_str()), self.frame, self.heap.alloc()),
                        },
                        self.heap,
                    ));
                }
            }
            Ok(())
        }

        fn format_row_label(&self, row: usize, out: &mut crate::engine_status::Label) {
            if row < self.walk.len() {
                crate::parallel_walk::format_item_short_label(
                    self.maker.records(),
                    self.walk.tabled(row),
                    48,
                    out,
                );
            }
        }

        fn infra_error(&self, msg: fmt::Arguments<'_>) -> CliError {
            box_err(
                ExportCliError::Walk {
                    symbol: [0; 32],
                    shown: owned_fmt(msg, self.frame, self.heap.alloc()),
                },
                self.heap,
            )
        }
    }

    let mut host = ExportWalkHost {
        start_row,
        root_count,
        used_parallel: false,
        snapshot: crates.snapshot(),
        dep_bzir_pool,
        shared_front,
        list,
        ids,
        builder,
        walk,
        lent,
        codes,
        in_mem_lir,
        row_lir_keys,
        pending_typed_batches,
        pending_body_ir_puts,
        dep_typed_program,
        dep_typed_toolchain,
        maker,
        unified,
        verified,
        edge_recorder,
        scratch,
        made_buf: Vec::new_in(heap.alloc()),
        outcomes,
        par_outcomes: Vec::new_in(heap.alloc()),
        pending_rows: Vec::new_in(heap.alloc()),
        compiled,
        cached,
        unkeyed,
        stubs,
        top_stats,
        lto_lir_capture,
        put_flusher: ExportPutFlusher::new(EXPORT_PUT_FLUSH_BATCH),
        store_failed: false,
        row_scratch,
        frame,
        heap,
    };

    let walk_res = crate::parallel_walk::run_native_walk(
        cx,
        clock,
        &factory,
        shared_front,
        worker_count,
        next_row,
        collect_sizes,
        crate::parallel_walk::WalkProgress::Screen {
            watch,
            verb: "compiling",
            hint: "lowering",
            bin: bin_label,
        },
        &mut host,
        heap.alloc(),
        heap,
    );
    match walk_res {
        Ok(()) => {
            host.flush_staged_puts()?;
        }
        Err(walk_err) => {
            if !host.store_failed {
                host.flush_staged_puts()?;
            }
            return Err(walk_err);
        }
    }

    host.unified.merge_stats(factory.unified_stats());
    factory.drain_hit_program_bzir(host.dep_typed_program);

    if host.used_parallel {
        let need_len = host.walk.len().saturating_sub(start_row);
        for rel in 0..need_len {
            let outcome = host.par_outcomes.get_mut(rel).and_then(Option::take).ok_or_else(|| {
                let row = start_row + rel;
                box_err(
                    ExportCliError::Walk {
                        symbol: host.walk.symbol(row).0,
                        shown: owned_fmt(
                            format_args!("missing outcome for walked row {row}"),
                            frame,
                            heap.alloc(),
                        ),
                    },
                    heap,
                )
            })?;
            host.outcomes.push(outcome);
        }
    }
    Ok(())
}

/// Summary metrics collected during one default JIT-on-call `blaze build`.
struct JitBuildSummary<'f> {
    output: &'f str,
    bytes: u64,
    unchanged: bool,
    has_pgo: bool,
    body_ids_ns: u64,
    emit_ns: u64,
}

/// Default `blaze build` (JIT-on-call + persisted PGO): checks the workspace, resolves minimal
/// `RunIds` + cached `NativeImage` + PGO key, preserves existing start-list/code roots, and emits
/// a tiny directly-executable self-describing `blaze-launcher` binary pinned to `standing.root`
/// (zero whole-program reachability walk, zero whole-program LTO, zero 500 MB static link).
#[expect(clippy::too_many_arguments, reason = "JIT build entry: each argument one capability or selected option")]
fn build_jit_program<'f>(
    cx: &Cx,
    mut standing: Standing<'f, '_>,
    picked: &run_package::Program<'f>,
    fs: &Fs,
    host: &bstd::host::Host,
    output_flag: Option<&str>,
    phases: &mut Phases,
    watch: &dyn blaze_screen::Watch,
) -> Result<JitBuildSummary<'f>, CliError> {
    let (frame, heap) = (standing.frame, standing.heap);
    let erased = Erased::new(frame);
    let bump = erased.bump();
    let alloc = bump.alloc();
    let output_path: &'f str = match output_flag {
        Some(path) => frame.alloc_str(path),
        None => picked.bin,
    };

    watch.see(blaze_screen::Step::Began(blaze_screen::Stage::Crates));
    let mut read = EngineRecords::new(heap.alloc());
    let seen = TreesSeen::default();
    let root = standing.checkout;
    let mut facts = start_facts(&standing, fs, phases, crate::lints::Lints::NONE);
    let answered = run_names::FromEngine { graph: standing.graph, names: standing.names };
    let at = run_names::program_row(cx, root, &answered, &mut *standing.store, &mut facts, picked.root, heap, frame)
        .map_err(CliError::RunNames)?;
    let owner = run_names::Owner::At(at);
    let found = run_names::found_answered(cx, &answered, owner, &mut *standing.store, &mut facts.bodies, &mut read, heap, frame)
        .map_err(CliError::RunNames)?;
    let program_found = found.program().ok_or_else(|| CliError::Start(StartError::NoProgram))?;
    let list = found.list().ok_or_else(|| CliError::Start(StartError::NoProgram))?;
    let closure = program_found.closure_in(alloc);
    let native = crate::engine_start::native_image_for_cached(cx, &mut standing, list, &closure, true, watch, frame).map_err(|error| {
        let shown = bstd::mem::format_in!(frame, "{error}").as_str().into();
        bstd::error::ignored(error, Ignore::KeptAsWords);
        CliError::Start(StartError::Native { shown })
    })?;

    watch.see(blaze_screen::Step::Began(blaze_screen::Stage::BodyIds));
    let asked = crate::run_ids::Asked::default();
    let began_ids = phases.now();
    let ids = body_ids(cx, &mut standing, list, &asked, bump)?;
    let ids_ns = phases.since(began_ids);
    let ids_line = ids.line(&asked, ids_ns);

    let cert = crate::engine_start::body_ids_cert(standing.root, standing.scope);
    let run_shape = blaze_ids::ContentId::of(crate::engine_start::RUN_SHAPE, picked.root.as_bytes());
    let run_list_name = crate::start_list::ListName::of(&run_shape);
    let ids_table = blaze_cas::Key(crate::run_ids::table_key(cert, standing.toolchain, &standing.tools).0);
    let workspace_id = crate::engine_start::workspace_anchor_id(list, alloc);
    let build_shape = build_program_shape(picked, workspace_id, list.key(at));
    let jit_boot_shape = blaze_ids::ContentId::of(JIT_BUILD_SHAPE, &build_shape.0);
    let jit_today = crate::start_list::Today {
        certificate: crate::start_list::Certificate::of_answer(&standing),
        name: crate::start_list::ListName::of(&jit_boot_shape),
        tables: [ids_table, blaze_cas::Key(native.key.0)],
    };
    let pgo_key = crate::pgo_store::pgo_ptr_key(build_shape);

    let lent = standing.lent;
    let mut extra_keys: AVec<'_, blaze_cas::Key> = Vec::new_in(alloc);
    let has_pgo = match crate::pgo_store::load_pgo(lent, &pgo_key) {
        Ok(Some((pgo_rec_key, _))) => {
            extra_keys.push(pgo_key);
            extra_keys.push(pgo_rec_key);
            true
        }
        Ok(None) => false,
        Err(why) => return Err(box_err(ExportCliError::Pgo(why), heap)),
    };
    // Root JIT boot tables (`ids_table`, `native.key`, `pgo`) under `JIT_BUILD_SHAPE`, and renew
    // `RUN_SHAPE` + `toolchain` in O(1) without overwriting or unrooting `blaze run` / `jit-exec`'s
    // JIT code/start-list root or `--release`'s AOT code root.
    crate::store::roots::keep_program(lent, &jit_today, None, extra_keys.as_slice())
        .map_err(|why| box_err(ExportCliError::KeepRoots { class: "jit program", why }, heap))?;
    crate::store::roots::renew_program(lent, &run_list_name);
    crate::store::roots::keep_toolchain(lent, standing.toolchain, &[], &[])
        .map_err(|why| box_err(ExportCliError::KeepRoots { class: "toolchain", why }, heap))?;

    let emit_began = phases.now();
    report_build_activity(watch, "building", picked.bin, None, 1, "jit launcher", 0);
    let scope_kind = match standing.scope {
        crate::engine_check::CheckScope::Whole => crate::launcher_stub::JitScopeKind::Whole,
        crate::engine_check::CheckScope::Bin { .. } => crate::launcher_stub::JitScopeKind::Bin,
        crate::engine_check::CheckScope::Test { .. } => {
            return Err(box_err(
                ExportCliError::JitLauncher { shown: owned_str("unexpected test scope in `blaze build`", heap.alloc()) },
                heap,
            ));
        }
    };
    let blaze_exe = host.exe().map_err(|why| {
        box_err(
            ExportCliError::JitLauncher { shown: owned_fmt(format_args!("current blaze executable path unavailable: {why}"), frame, heap.alloc()) },
            heap,
        )
    })?;
    let launcher_path =
        crate::own_process::launcher_beside(&blaze_exe, frame).map_err(|why| box_err(ExportCliError::LauncherBeside(why), heap))?;
    let checkout_abs = standing.place.served.root_text().ok_or_else(|| {
        box_err(
            ExportCliError::JitLauncher { shown: owned_str("checkout absolute path is unavailable for JIT executable", heap.alloc()) },
            heap,
        )
    })?;
    let store_home = standing.place.home.ok_or_else(|| {
        box_err(
            ExportCliError::JitLauncher { shown: owned_str("HOME is unset; JIT executable requires a store home path", heap.alloc()) },
            heap,
        )
    })?;

    let (bytes_written, unchanged) = if !cx.is_simulated() {
        let (mtime_ns, size) = crate::launcher_stub::stat_file(launcher_path.as_str()).map_err(|why| {
            box_err(
                ExportCliError::JitLauncher {
                    shown: owned_fmt(format_args!("stat `{}` failed: {why}", launcher_path.as_str()), frame, heap.alloc()),
                },
                heap,
            )
        })?;
        // Ensure `<store_home>/.blaze/v2/run` exists and compute the deterministic geometry sidecar path.
        let run_dir_rel = Path::new(".blaze/v2/run").map_err(|e| box_err(ExportCliError::OutputPath(e), heap))?;
        let _ = fs.home(cx, store_home, &run_dir_rel);
        let path_hash = blaze_blake3::hash(launcher_path.as_str().as_bytes());
        let sidecar_path = bstd::mem::format_in!(
            frame,
            "{}/.blaze/v2/run/launcher-geom-{}.bin",
            store_home.trim_end_matches('/'),
            blaze_hex::Hex(&path_hash[..8]),
        );
        let pid = u32::try_from(blaze_sys::posix::thread::getpid()).unwrap_or(0);
        // Load cached 128-byte geometry keyed by `(mtime_ns, size)` so repeat builds NEVER
        // re-read, re-hash, or re-scan the ~25 MB template `blaze-launcher` binary.
        let mut cached_launcher_bytes: Option<AVec<'_, u8>> = None;
        let geom = if let Some(hit) = crate::launcher_stub::read_geometry_sidecar(sidecar_path.as_str())
            .filter(|g| g.matches(mtime_ns, size))
        {
            hit
        } else {
            let bytes = crate::launcher_stub::read_file_bytes(launcher_path.as_str(), alloc).map_err(|why| {
                box_err(
                    ExportCliError::JitLauncher {
                        shown: owned_fmt(format_args!("reading `{}` failed: {why}", launcher_path.as_str()), frame, heap.alloc()),
                    },
                    heap,
                )
            })?;
            let launcher_digest = blaze_ids::ContentId::of("blaze-cli jit launcher binary 1", bytes.as_slice()).0;
            let slot_offset = crate::launcher_stub::find_stub_slot(bytes.as_slice()).map_err(|why| {
                box_err(
                    ExportCliError::JitLauncher {
                        shown: owned_fmt(format_args!("locating EMBEDDED_STUB_SLOT in `{}`: {why}", launcher_path.as_str()), frame, heap.alloc()),
                    },
                    heap,
                )
            })?;
            let (codesig_off, page_hashes_off, page_size) = {
                #[cfg(target_os = "macos")]
                {
                    match crate::launcher_stub::inspect_macho_fast_resign(
                        bytes.as_slice(),
                        slot_offset,
                        crate::launcher_stub::STUB_SLOT_SIZE,
                    ) {
                        Ok(Some(info)) => (info.codesig_off, info.page_hashes_off, info.page_size),
                        Ok(None) | Err(_) => (0, 0, 0),
                    }
                }
                #[cfg(not(target_os = "macos"))]
                {
                    (0u64, 0u64, 0u32)
                }
            };
            let fresh = crate::launcher_stub::LauncherGeometry {
                mtime_ns,
                size,
                slot_off: slot_offset as u64,
                codesig_off,
                page_hashes_off,
                page_size,
                launcher_digest,
            };
            let _ = crate::launcher_stub::write_geometry_sidecar(sidecar_path.as_str(), &fresh, pid, alloc);
            cached_launcher_bytes = Some(bytes);
            fresh
        };

        let manifest = crate::launcher_stub::JitBuildManifest {
            blaze: String::from_str_in(&blaze_exe, alloc),
            checkout: String::from_str_in(checkout_abs, alloc),
            store_home: String::from_str_in(store_home, alloc),
            cargo_home: standing.place.cargo_home.map(|c| String::from_str_in(c, alloc)),
            sdk_root: standing.place.sdk.ok().map(|sdk| String::from_str_in(sdk.folder(), alloc)),
            cert: standing.root.0,
            package: String::from_str_in(picked.package, alloc),
            bin: String::from_str_in(picked.bin, alloc),
            manifest: String::from_str_in(picked.manifest, alloc),
            root: String::from_str_in(picked.root, alloc),
            edition: String::from_str_in(picked.edition, alloc),
            scope_kind,
            toolchain: standing.toolchain.0,
            pgo_key: pgo_key.0.0,
            launcher_digest: geom.launcher_digest,
        };
        let mut manifest_text = String::new_in(alloc);
        manifest.encode(&mut manifest_text);

        // Fast unchanged check: stat + single 16 KiB `pread` at `geom.slot_off` (zero 25 MB read).
        let mut existing_slot = [0u8; crate::launcher_stub::STUB_SLOT_SIZE];
        let is_unchanged = crate::launcher_stub::read_slot_at(output_path, geom.slot_off, geom.size, &mut existing_slot)
            .ok()
            .is_some_and(|present| {
                present && crate::launcher_stub::decode_patched_slot(&existing_slot) == Some(manifest_text.as_bytes())
            });
        if is_unchanged {
            (geom.size, true)
        } else {
            ensure_output_parent_dir(cx, fs, output_path, heap)?;
            match crate::launcher_stub::clone_and_patch_launcher(
                launcher_path.as_str(),
                output_path,
                &geom,
                manifest_text.as_bytes(),
                pid,
                alloc,
            ) {
                Ok(crate::launcher_stub::ClonePatchOutcome::ClonedFast | crate::launcher_stub::ClonePatchOutcome::CopiedFast) => {
                    (geom.size, false)
                }
                Ok(crate::launcher_stub::ClonePatchOutcome::NeedsFullResign) => {
                    // Non-1-blob Mach-O signature: full read + patch + full ad-hoc resign.
                    let mut launcher_bytes = match cached_launcher_bytes {
                        Some(bytes) => bytes,
                        None => crate::launcher_stub::read_file_bytes(launcher_path.as_str(), alloc).map_err(|why| {
                            box_err(
                                ExportCliError::JitLauncher {
                                    shown: owned_fmt(format_args!("reading `{}` failed: {why}", launcher_path.as_str()), frame, heap.alloc()),
                                },
                                heap,
                            )
                        })?,
                    };
                    let slot_offset = geom.slot_off as usize;
                    crate::launcher_stub::patch_stub_slot(launcher_bytes.as_mut_slice(), slot_offset, manifest_text.as_bytes()).map_err(|why| {
                        box_err(
                            ExportCliError::JitLauncher { shown: owned_fmt(format_args!("patching EMBEDDED_STUB_SLOT: {why}"), frame, heap.alloc()) },
                            heap,
                        )
                    })?;
                    #[cfg(target_os = "macos")]
                    crate::launcher_stub::resign_macho_after_patch(&mut launcher_bytes, slot_offset, crate::launcher_stub::STUB_SLOT_SIZE).map_err(|why| {
                        box_err(
                            ExportCliError::JitLauncher { shown: owned_fmt(format_args!("Mach-O ad-hoc re-sign failed: {why}"), frame, heap.alloc()) },
                            heap,
                        )
                    })?;
                    write_executable(cx, fs, output_path, launcher_bytes.as_slice(), heap)?;
                    (launcher_bytes.len() as u64, false)
                }
                Err(why) => {
                    return Err(box_err(
                        ExportCliError::JitLauncher {
                            shown: owned_fmt(format_args!("cloning/patching `{}` -> `{output_path}`: {why}", launcher_path.as_str()), frame, heap.alloc()),
                        },
                        heap,
                    ));
                }
            }
        }
    } else {
        let mut launcher_bytes = crate::launcher_stub::read_file_bytes(launcher_path.as_str(), alloc).map_err(|why| {
            box_err(
                ExportCliError::JitLauncher {
                    shown: owned_fmt(format_args!("reading `{}` failed: {why}", launcher_path.as_str()), frame, heap.alloc()),
                },
                heap,
            )
        })?;
        let launcher_digest = blaze_ids::ContentId::of("blaze-cli jit launcher binary 1", launcher_bytes.as_slice()).0;
        let manifest = crate::launcher_stub::JitBuildManifest {
            blaze: String::from_str_in(&blaze_exe, alloc),
            checkout: String::from_str_in(checkout_abs, alloc),
            store_home: String::from_str_in(store_home, alloc),
            cargo_home: standing.place.cargo_home.map(|c| String::from_str_in(c, alloc)),
            sdk_root: standing.place.sdk.ok().map(|sdk| String::from_str_in(sdk.folder(), alloc)),
            cert: standing.root.0,
            package: String::from_str_in(picked.package, alloc),
            bin: String::from_str_in(picked.bin, alloc),
            manifest: String::from_str_in(picked.manifest, alloc),
            root: String::from_str_in(picked.root, alloc),
            edition: String::from_str_in(picked.edition, alloc),
            scope_kind,
            toolchain: standing.toolchain.0,
            pgo_key: pgo_key.0.0,
            launcher_digest,
        };
        let mut manifest_text = String::new_in(alloc);
        manifest.encode(&mut manifest_text);
        let slot_offset = crate::launcher_stub::find_stub_slot(launcher_bytes.as_slice()).map_err(|why| {
            box_err(
                ExportCliError::JitLauncher {
                    shown: owned_fmt(format_args!("locating EMBEDDED_STUB_SLOT in `{}`: {why}", launcher_path.as_str()), frame, heap.alloc()),
                },
                heap,
            )
        })?;
        crate::launcher_stub::patch_stub_slot(launcher_bytes.as_mut_slice(), slot_offset, manifest_text.as_bytes()).map_err(|why| {
            box_err(
                ExportCliError::JitLauncher { shown: owned_fmt(format_args!("patching EMBEDDED_STUB_SLOT: {why}"), frame, heap.alloc()) },
                heap,
            )
        })?;
        #[cfg(target_os = "macos")]
        crate::launcher_stub::resign_macho_after_patch(&mut launcher_bytes, slot_offset, crate::launcher_stub::STUB_SLOT_SIZE).map_err(|why| {
            box_err(
                ExportCliError::JitLauncher { shown: owned_fmt(format_args!("Mach-O ad-hoc re-sign failed: {why}"), frame, heap.alloc()) },
                heap,
            )
        })?;
        write_executable(cx, fs, output_path, launcher_bytes.as_slice(), heap)?;
        (launcher_bytes.len() as u64, false)
    };
    let emit_ns = phases.since(emit_began);
    let ids_line = crate::run_ids::IdsLine { read: asked.bodies(), folded: asked.reads(), ..ids_line };
    phases.run_names = Some(run_names::NamesRead::of(read.counts(), &seen).with_ids(ids_line));
    if let Some(why) = seen.refused() {
        return Err(CliError::RunNames(run_names::RunNamesError::Trees { why }));
    }

    Ok(JitBuildSummary {
        output: output_path,
        bytes: bytes_written,
        unchanged,
        has_pgo,
        body_ids_ns: ids_ns,
        emit_ns,
    })
}

/// Prints the concise one-line summary for a default JIT-on-call `blaze build`.
fn print_jit_summary(
    cx: &Cx,
    summary: &JitBuildSummary<'_>,
    wall_ns: u64,
    stats: bool,
    out: &Out,
    err: &Out,
) -> Result<(), CliError> {
    let wall_ms = wall_ns / 1_000_000;
    if summary.unchanged {
        out.line(cx, format_args!("built {} (jit-on-call, unchanged, {} bytes, {} ms)", summary.output, summary.bytes, wall_ms))?;
    } else {
        out.line(cx, format_args!("built {} (jit-on-call, {} bytes, {} ms)", summary.output, summary.bytes, wall_ms))?;
    }
    if stats {
        err.line(
            cx,
            format_args!(
                "build stats: mode=jit-on-call unchanged={} pgo={} bytes={} body_ids={}ms emit={}ms wall={}ms",
                summary.unchanged,
                summary.has_pgo,
                summary.bytes,
                summary.body_ids_ns / 1_000_000,
                summary.emit_ns / 1_000_000,
                wall_ms,
            ),
        )?;
    }
    Ok(())
}

/// Accumulated row counts produced during the reachability walk phases of `export_program`.
#[derive(Default)]
struct ExportWalkCounts {
    compiled: usize,
    cached: usize,
    unkeyed: usize,
    stubs: usize,
}

/// Outputs of whole-program all-crate ThinLTO + post-LTO extra walk ([`run_export_lto_phase`]).
struct ExportLtoPhaseOut {
    lto_times: ExportLtoTimes,
    lto_bodies: usize,
    lto_inlined: usize,
    lto_hot_symbols: AVec<'static, CodeSymbol>,
    lto_profile_digest: [u8; 32],
    lto_touched_keys: blaze_own::Vec<blaze_cas::Key, crate::store::plain_place::StoreAlloc>,
    lto_touched_toolchain_any: bool,
    persisted_inmem_lir: usize,
    extra_walked: bool,
    unified_stats: crate::run_parent::UnifiedFastPathStats,
}

/// Assembled `ProgramIn` slices produced by [`assemble_export_rows`].
struct AssembledProgram<'p> {
    functions: AVec<'static, Function<'p>>,
    symbol_names: AVec<'static, (CodeSymbol, &'p str)>,
    data: AVec<'static, Data<'p>>,
    tls_count: usize,
    tls_runtime: Option<TlsRuntime>,
}

/// Linked native executable bytes, optional `.blaze-slots` sidecar bytes, and telemetry from
/// [`link_export_program`].
struct LinkedExport {
    exe_bytes: AVec<'static, u8>,
    slot_path: Option<AString<'static>>,
    next_slot_table_bytes: Option<AVec<'static, u8>>,
    skip_exe_write: bool,
    exported: Exported,
    link_times: ExportLinkTimes,
    delta_report: DeltaLinkReport,
}

/// Phase 1 of `export_program`: runs the initial serial-to-parallel whole-program reachability
/// walk, flushes buffered dep/toolchain `Typed` and `BZIR01` records, and persists the walk's
/// verified cache, `BLZCEG01` call-graph edges, and closing roots checkpoint before LTO runs.
#[inline(never)]
#[expect(clippy::too_many_arguments, reason = "export walk phase borrows command-scoped build tables directly without self-referential wrappers")]
fn run_export_walk_phase<'a, 'f, 'p, 'n, 'uh, D: blaze_core::Driver>(
    cx: &Cx,
    clock: &bstd::clock::Clock,
    root: &bstd::fs::Dir<bstd::fs::ReadWrite>,
    crates: run_names::RunCrates<'_>,
    sync_typed_export: crate::engine_body_record::SyncTypedFrom<'_>,
    dep_bzir_pool: &DepBodyIrPool,
    shared_front: &SharedLazyFrontHandle,
    maker_procs: &dyn crate::job_texts::ProcsByNeed<'p>,
    list: &blaze_world::crate_list::CrateList<'_>,
    ids: &crate::run_ids::RunIds<'_>,
    builder: &blaze_ladder::code_records::Builder,
    maker_entry: Option<ItemKey>,
    maker_start: blaze_ladder::run::special::MakerStart,
    export_workers: usize,
    root_count: usize,
    build_shape: blaze_ids::ContentId,
    today: &crate::start_list::Today,
    closed_crates_digest: [u8; 32],
    export_verified_id: blaze_ids::ContentId,
    lto_producer_digest: [u8; 32],
    walk_lto_capture: Option<(ExportLtoMachine, [u8; 32], EmitMode)>,
    walk: &mut Walk<'a>,
    next_row: &mut usize,
    lent: &blaze_cas::plain::Lent<D, crate::store::plain_place::StoreAlloc>,
    codes: &mut HomeCodeStore<'_, D>,
    in_mem_lir: &mut InMemLirSlab,
    row_lir_keys: &mut Vec<Option<[u8; 32]>, SharedAlloc<'static>>,
    pending_typed_batches: &mut Vec<crate::engine_body_record::WorkerTypedBatch, SharedAlloc<'static>>,
    pending_body_ir_puts: &mut Vec<crate::parallel_walk::NativeDepBodyIr, SharedAlloc<'static>>,
    dep_typed_program: &mut AVec<'a, blaze_cas::Key>,
    dep_typed_toolchain: &mut AVec<'a, blaze_cas::Key>,
    maker: &mut Maker<'n, crate::run_ids::Runnable, SharedTyping<crate::engine_body_record::StoreTyped<'n>>>,
    unified: &mut ExportUnifiedState<'uh, 'n>,
    verified: &mut crate::test_cache::VerifiedCache,
    edge_recorder: &mut WalkEdgeRecorder<'a>,
    scratch: &mut Scratch<'a>,
    outcomes: &mut AVec<'a, RowOutcome>,
    counts: &mut ExportWalkCounts,
    mut top_stats: Option<&mut CompileTopStats>,
    phases: &Phases,
    watch: &dyn blaze_screen::Watch,
    bin_label: &str,
    row_scratch: &mut Frame,
    frame: &'f Frame,
    heap: &'static blaze_own::Heap,
) -> Result<u64, CliError> {
    let mut serial_made_buf: AVec<'_, u8> = Vec::new_in(heap.alloc());
    let walk_began = phases.now();
    let mut uncached_verifies = 0usize;
    report_build_activity(watch, "compiling", bin_label, Some((0, walk.len())), 1, "lowering", 0);
    {
        let _walk_span = cx.span("export: walk reachable functions");
        while *next_row < walk.len() {
            if export_workers >= 1 && counts.compiled.saturating_add(uncached_verifies) >= EXPORT_PAR_MIN_MISSES {
                walk_remaining_parallel(
                    cx,
                    clock,
                    root,
                    crates,
                    sync_typed_export,
                    dep_bzir_pool,
                    shared_front,
                    maker_procs,
                    list,
                    ids,
                    builder,
                    maker_entry,
                    maker_start,
                    export_workers,
                    root_count,
                    walk,
                    next_row,
                    lent,
                    codes,
                    in_mem_lir,
                    row_lir_keys,
                    pending_typed_batches,
                    pending_body_ir_puts,
                    dep_typed_program,
                    dep_typed_toolchain,
                    maker,
                    unified,
                    verified,
                    edge_recorder,
                    scratch,
                    outcomes,
                    &mut counts.compiled,
                    &mut counts.cached,
                    &mut counts.unkeyed,
                    &mut counts.stubs,
                    top_stats.as_deref_mut(),
                    walk_lto_capture,
                    watch,
                    bin_label,
                    row_scratch,
                    frame,
                    heap,
                )?;
                break;
            }
            if *next_row == 0 || (*next_row).is_multiple_of(16) {
                let elapsed_ms = phases.since(walk_began) / 1_000_000;
                report_build_activity(watch, "compiling", bin_label, Some((*next_row, walk.len())), 1, "lowering", elapsed_ms);
            }
            let row = *next_row;
            *next_row += 1;
            let tabled = walk.tabled(row);
            let symbol = walk.symbol(row);
            let kind = walk.kind(row);
            let proof = ids.runnable(tabled).map_err(|why| {
                let krate = crate_of_item(list, tabled, heap.alloc());
                box_err(
                    ExportCliError::NotChecked {
                        krate,
                        function: tabled,
                        symbol: symbol.0,
                        row,
                        reached: walk.len(),
                        compiled: counts.compiled,
                        cached: counts.cached,
                        why,
                    },
                    heap,
                )
            })?;
            let enclosers = crate::test_drive::suite_cache::local_enclosers_of(walk, row, tabled);
            let mut verify_maker = LazyVerifyMaker {
                maker: &mut *maker,
                shared: shared_front,
                enclosers: &enclosers,
                ids,
                verified: &mut *verified,
                unified: Some(&mut *unified),
                prepared: false,
                uncached_verifies: 0,
                last_verified_closed: None,
            };
            let accept_lir_stubs = matches!(walk_lto_capture, Some((_, _, EmitMode::LirOnly)));
            let mut store = LirOnlyCodeStore::new(&mut *codes, accept_lir_stubs);
            let step = step_row_serial_with_edges(
                walk,
                row,
                ids,
                &mut store,
                builder,
                &mut verify_maker,
                &proof,
                &edge_recorder.prev,
                MOST_WALKED,
                scratch,
                &mut serial_made_buf,
            );
            uncached_verifies = uncached_verifies.saturating_add(verify_maker.uncached_verifies);
            let verified_closed = verify_maker.last_verified_closed;
            drop(verify_maker);
            drop(store);
            match step {
                Ok((Stepped::Found(key), was_edge_hit)) => {
                    counts.cached += 1;
                    let outcome = if was_edge_hit {
                        RowOutcome::Keyed(key)
                    } else {
                        found_outcome(codes, key)
                    };
                    edge_recorder.record_row(
                        walk,
                        row,
                        key,
                        was_edge_hit,
                        verified_closed,
                        ids,
                        row_scratch,
                        frame,
                        heap,
                    )?;
                    outcomes.push(outcome);
                }
                Ok((Stepped::Made(key), _)) => {
                    counts.compiled += 1;
                    if let Some(hit_key) = unified.take_hit_program_bzir() {
                        dep_typed_program.push(hit_key);
                    }
                    if kind == RowKind::Instance
                        && let Some((ir_key, class)) = ids.lookup().dep_body_ir_key(tabled)
                    {
                        if crates.snapshot().get(blaze_drive::Key(ir_key.0)).ok().flatten().is_some() {
                            if matches!(class, blaze_ladder::code_records::CodeClass::Program) {
                                dep_typed_program.push(ir_key);
                            }
                        } else if dep_bzir_pool.try_claim(tabled)
                            && let Some(bytes) = maker.encode_bzir01_in(tabled, heap.shared())
                        {
                            dep_bzir_pool.insert_bytes(tabled, bytes.as_slice());
                            pending_body_ir_puts.push(crate::parallel_walk::NativeDepBodyIr {
                                key: ir_key,
                                class,
                                bytes,
                            });
                        }
                    }
                    let made_bytes = serial_made_buf.as_slice();
                    let is_stub = made_bytes.starts_with(LIR_STUB_MAGIC);
                    let is_closed = record_verified_made(verified, symbol, tabled, walk.name(row), made_bytes, key, ids, builder, row_scratch);
                    edge_recorder.record_row(
                        walk,
                        row,
                        key,
                        false,
                        is_closed,
                        ids,
                        row_scratch,
                        frame,
                        heap,
                    )?;
                    if let (Some((machine, producer_digest, _)), Some(lir)) = (
                        walk_lto_capture,
                        unified.take_captured_lir().or_else(|| maker.take_captured_lir()),
                    ) {
                        let _ = retain_walk_built_lir(
                            lent,
                            in_mem_lir,
                            row_lir_keys,
                            walk,
                            row,
                            key,
                            None,
                            lir,
                            ids,
                            machine,
                            producer_digest,
                            dep_typed_program,
                            dep_typed_toolchain,
                            frame,
                            heap,
                        )?;
                    }
                    if let Some(top) = top_stats.as_deref_mut()
                        && let Some(sizes) = maker.take_last_make()
                    {
                        top.record_sizes(&sizes);
                    }
                    if is_stub {
                        outcomes.push(RowOutcome::LirStubKeyed(key));
                    } else {
                        outcomes.push(RowOutcome::Keyed(key));
                    }
                }
                Ok((Stepped::Unkeyed(_), _)) => {
                    counts.unkeyed += 1;
                    if let Some(top) = top_stats.as_deref_mut()
                        && let Some(sizes) = maker.take_last_make()
                    {
                        top.record_sizes(&sizes);
                    }
                    let made_bytes = serial_made_buf.as_slice();
                    let is_stub = made_bytes.starts_with(LIR_STUB_MAGIC);
                    let mut copied: Vec<u8, SharedAlloc<'static>> = Vec::with_capacity_in(made_bytes.len(), heap.shared());
                    copied.extend_from_slice(made_bytes);
                    if is_stub {
                        outcomes.push(RowOutcome::LirStub { stub: copied });
                    } else {
                        outcomes.push(RowOutcome::Unkeyed(copied));
                    }
                }
                Err(why) if row >= root_count && kind == RowKind::Instance && why.scope() == blaze_ladder::scope::Scope::One => {
                    let stub_bytes = make_unbuilt_stub_record(
                        symbol,
                        format_args!("blaze build: called unbuilt function: {why}"),
                        row_scratch,
                        heap,
                    )
                    .map_err(|e| box_err(e, heap))?;
                    counts.stubs += 1;
                    outcomes.push(RowOutcome::UnbuiltStub(stub_bytes));
                }
                Err(why) => {
                    return Err(box_err(
                        ExportCliError::Walk { symbol: symbol.0, shown: owned_fmt(format_args!("{why}"), frame, heap.alloc()) },
                        heap,
                    ));
                }
            }
        }
    }
    let walk_ns = phases.since(walk_began);
    drop(serial_made_buf);

    // Flush deduplicated dep/toolchain `Typed` and `BZIR01` records buffered during the parallel
    // walk in one post-walk batch before committing roots.
    flush_worker_typed_batches(
        lent,
        pending_typed_batches,
        dep_typed_program,
        dep_typed_toolchain,
        frame,
        heap,
    )?;
    flush_dep_body_ir_puts(
        lent,
        pending_body_ir_puts,
        dep_typed_program,
        dep_typed_toolchain,
        frame,
        heap,
    )?;

    // Commit and root all compiled `CodeRecord`s, persisted `BLZCEG01` walk edge caches, and
    // dep/toolchain `Typed` batches BEFORE LTO or `blaze_export::export()` runs, so a
    // downstream LTO/linker/output failure never discards compiled work, and unlent store arena
    // chunks are freed before linking.
    verified
        .save_split(lent, export_verified_id, *today.certificate.bytes(), closed_crates_digest, heap.alloc())
        .map_err(|why| box_err(ExportCliError::VerifiedCache { at: "save", why }, heap))?;
    edge_recorder.save_into(
        lent,
        build_shape,
        *today.certificate.bytes(),
        closed_crates_digest,
        lto_producer_digest,
        dep_typed_program,
        frame,
        heap,
    )?;
    checkpoint_export_roots(
        lent,
        today,
        builder.toolchain,
        codes,
        &maker.typing().kept,
        dep_typed_program.as_slice(),
        dep_typed_toolchain.as_slice(),
        &[],
        heap,
    )?;
    Ok(walk_ns)
}

/// Phase 2 of `export_program`: runs whole-program all-crate ThinLTO + host-ISA SOTA emission,
/// persists walk-built `BLZLIR02` payloads, walks any post-LTO newly discovered symbols, flushes
/// pending dep/toolchain records, and releases walk-only buffers before assembly/linking.
#[inline(never)]
#[expect(clippy::too_many_arguments, reason = "export LTO phase borrows command-scoped build tables and consumes walk-only state before assembly")]
fn run_export_lto_phase<'a, 'f, 'p, 'n, 'uh, D: blaze_core::Driver>(
    cx: &Cx,
    workers: core::num::NonZeroU32,
    clock: &bstd::clock::Clock,
    root: &bstd::fs::Dir<bstd::fs::ReadWrite>,
    crates: run_names::RunCrates<'_>,
    sync_typed: crate::engine_body_record::SyncTypedFrom<'_>,
    dep_bzir_pool: &DepBodyIrPool,
    shared_front: &SharedLazyFrontHandle,
    records: &'n blaze_ladder::front2::source::Records<'n>,
    maker_procs: &dyn crate::job_texts::ProcsByNeed<'p>,
    list: &blaze_world::crate_list::CrateList<'_>,
    ids: &crate::run_ids::RunIds<'_>,
    builder: &blaze_ladder::code_records::Builder,
    isa: blaze_emit::Isa,
    maker_entry: Option<ItemKey>,
    maker_start: blaze_ladder::run::special::MakerStart,
    roots_entry: CodeSymbol,
    export_workers: usize,
    root_count: usize,
    build_shape: blaze_ids::ContentId,
    today: &crate::start_list::Today,
    closed_crates_digest: [u8; 32],
    lto_producer_digest: [u8; 32],
    lto_began: bstd::clock::Instant,
    walk: &mut Walk<'a>,
    next_row: &mut usize,
    lent: &blaze_cas::plain::Lent<D, crate::store::plain_place::StoreAlloc>,
    codes: &mut HomeCodeStore<'_, D>,
    in_mem_lir: InMemLirSlab,
    row_lir_keys: Vec<Option<[u8; 32]>, SharedAlloc<'static>>,
    persisted_pgo: Option<AVec<'_, u8>>,
    mut pending_typed_batches: Vec<crate::engine_body_record::WorkerTypedBatch, SharedAlloc<'static>>,
    mut pending_body_ir_puts: Vec<crate::parallel_walk::NativeDepBodyIr, SharedAlloc<'static>>,
    dep_typed_program: &mut AVec<'a, blaze_cas::Key>,
    dep_typed_toolchain: &mut AVec<'a, blaze_cas::Key>,
    maker: &mut Maker<'n, crate::run_ids::Runnable, SharedTyping<crate::engine_body_record::StoreTyped<'n>>>,
    mut unified: ExportUnifiedState<'uh, 'n>,
    mut verified: crate::test_cache::VerifiedCache,
    mut edge_recorder: WalkEdgeRecorder<'a>,
    mut scratch: Scratch<'a>,
    mut row_scratch: Frame,
    outcomes: &mut AVec<'a, RowOutcome>,
    counts: &mut ExportWalkCounts,
    top_stats: Option<&mut CompileTopStats>,
    phases: &Phases,
    watch: &(dyn blaze_screen::Watch + Sync),
    bin_label: &str,
    frame: &'f Frame,
    heap: &'static blaze_own::Heap,
) -> Result<ExportLtoPhaseOut, CliError> {
    // Whole-program all-crate bottom-up content-addressed ThinLTO + host-ISA SOTA emission across
    // `Workspace`, `Locked` third-party dependencies, and `Toolchain` (`core`/`alloc`/`std`)
    // (cached in `Namespace::LOCAL` under Merkle SCC keys `BLZOLT01`, never polluting portable
    // `HomeCodeStore`).
    watch.see(blaze_screen::Step::Began(blaze_screen::Stage::Lto));
    report_build_activity(
        watch,
        "lto",
        bin_label,
        Some((0, outcomes.len())),
        export_workers.max(1),
        "thin-lto",
        0,
    );
    enum DirectCallSource<'r> {
        Record(&'r [u8]),
        LirStub(&'r [u8]),
    }
    let mut eligible_rows: AVec<'_, usize> = Vec::with_capacity_in(outcomes.len(), heap.alloc());
    let mut row_call_sources: AVec<'_, Option<DirectCallSource<'_>>> = Vec::with_capacity_in(outcomes.len(), heap.alloc());
    for (row, outcome) in outcomes.iter().enumerate() {
        let call_src = if walk.kind(row) == RowKind::Instance && !matches!(outcome, RowOutcome::UnbuiltStub(_)) {
            eligible_rows.push(row);
            match outcome {
                RowOutcome::Keyed(key) => entry_of(&*codes, *key)
                    .ok()
                    .flatten()
                    .and_then(|e| {
                        if e.starts_with(LIR_STUB_MAGIC) {
                            Some(DirectCallSource::LirStub(e))
                        } else {
                            statics::entry_record(e).ok().map(DirectCallSource::Record)
                        }
                    }),
                RowOutcome::Unkeyed(bytes) => statics::entry_record(bytes.as_slice())
                    .ok()
                    .map(DirectCallSource::Record),
                RowOutcome::LirStub { stub, .. } => Some(DirectCallSource::LirStub(stub.as_slice())),
                RowOutcome::LirStubKeyed(key) => entry_of(&*codes, *key)
                    .ok()
                    .flatten()
                    .map(DirectCallSource::LirStub),
                RowOutcome::Lto { record, .. } => Some(DirectCallSource::Record(record.as_slice())),
                RowOutcome::LtoCached(_) | RowOutcome::UnbuiltStub(_) => None,
            }
        } else {
            None
        };
        row_call_sources.push(call_src);
    }
    let mut lto_opts = blaze_ladder::run::make_one::export_lto::ExportLtoOpts::for_export(isa);
    if crate::store::TRUSTED_BUILDER {
        // Trusted builders emit portable SOTA features so R2-published `std` + `bstd` SOTA
        // records run on every arm64 Mac/Linux machine without SIGILL.
        lto_opts.machine = crate::own_process::portable_sota_machine(isa);
    }
    let lto_machine_features = lto_opts.machine.features;
    lto_opts.pgo_bytes = persisted_pgo.as_deref();
    let lto_runner = CliLtoRunner { cx, workers };
    let lto_progress = CliLtoProgress::new(
        watch,
        clock,
        lto_began,
        bin_label,
        &*walk,
        records,
        export_workers.max(1),
        heap.shared(),
    );
    let lto_cache = HomeLtoCache::new(
        lent,
        &*walk,
        outcomes.as_slice(),
        ids,
        lto_producer_digest,
        phases,
        lto_began,
        frame,
        heap,
        (!in_mem_lir.is_empty()).then_some(&in_mem_lir),
        row_lir_keys.as_slice(),
        Some(&lto_progress),
    );
    let lto_out = {
        let _lto_span = cx.span("export: all-crate LTO");
        let mut lir_builder = CliExportLirBuilder {
            cx,
            clock,
            root,
            crates,
            sync_typed,
            dep_bzir_pool,
            shared_front,
            records,
            procs: maker_procs,
            ids,
            builder,
            maker_entry,
            maker_start,
            worker_count: export_workers,
            walk: &*walk,
            maker: &mut *maker,
            unified_stats: crate::run_parent::UnifiedFastPathStats::default(),
            heap,
            worker_fault: None,
        };
        let row_sources_slice = row_call_sources.as_slice();
        let arch = lto_opts.machine.arch;
        let optimized = optimize_export_all_par_with_calls(
            &*walk,
            eligible_rows.as_slice(),
            |row| ids.grain(walk.tabled(row)) == Some(crate::run_ids::Grain::Workspace),
            |row| ids.grain(walk.tabled(row)) == Some(crate::run_ids::Grain::Toolchain),
            |row| matches!(row_sources_slice.get(row), Some(Some(DirectCallSource::LirStub(_)))),
            |row, node_by_sym, out| match row_sources_slice.get(row).and_then(Option::as_ref) {
                Some(DirectCallSource::Record(rec_bytes)) => {
                    extract_direct_calls(rec_bytes, arch, node_by_sym, out);
                }
                Some(DirectCallSource::LirStub(stub_bytes)) => {
                    out.clear();
                    if let Ok(view) = LirStubView::read(stub_bytes) {
                        view.each_direct_call(|sym| {
                            if let Some(&node_idx) = node_by_sym.get(&sym)
                                && let Ok(node_u32) = u32::try_from(node_idx)
                            {
                                out.push(node_u32);
                            }
                        });
                    }
                }
                None => out.clear(),
            },
            &mut lir_builder,
            lto_opts,
            heap.shared(),
            heap.alloc(),
            &lto_runner,
            &lto_cache,
        );
        unified.merge_stats(lir_builder.unified_stats);
        // A worker fault the batch's `ExportLtoError` could not hold is the cause the export
        // returns (the batch error only stands for it).
        match (optimized, lir_builder.worker_fault.take()) {
            (Ok(out), None) => out,
            (Err(why), None) => {
                return Err(box_err(
                    ExportCliError::Lto { shown: owned_fmt(format_args!("{why}"), frame, heap.alloc()) },
                    heap,
                ));
            }
            (Err(why), Some(fault)) => {
                bstd::error::ignored(why, Ignore::LtoWorkerFaultReturned);
                return Err(box_err(ExportCliError::LtoWorker(fault), heap));
            }
            (Ok(_), Some(fault)) => return Err(box_err(ExportCliError::LtoWorker(fault), heap)),
        }
    };
    drop(row_call_sources);
    drop(eligible_rows);
    drop(persisted_pgo);
    if let Some(cache_err) = lto_cache.take_error() {
        return Err(box_err(ExportCliError::LtoCache(cache_err), heap));
    }
    let (lto_touched_keys, lto_touched_toolchain) = lto_cache.into_touched_keys();
    drop(lto_progress);
    // Batch-persist walk-built `BLZLIR02` payloads in deterministic key order and reclaim slab
    // memory before assemble/link (zero walk-time CAS stalls, zero cold LTO CAS reads).
    let persisted_inmem_lir = in_mem_lir.drain_persist_into(
        lent,
        dep_typed_program,
        dep_typed_toolchain,
        frame,
        heap,
    )?;
    drop(row_lir_keys);
    let lto_touched_toolchain_any = !lto_touched_toolchain.is_empty();
    dep_typed_toolchain.extend_from_slice(lto_touched_toolchain.as_slice());
    let lto_times = lto_out.times;
    let lto_bodies = lto_out.optimized_bodies;
    let lto_inlined = lto_out.total_inlined;
    let lto_hot_symbols = lto_out.hot_symbols;
    let lto_profile_digest = lto_out.profile_digest;
    let mut extra_roots: Vec<(Option<usize>, ItemKey, Vec<u8, SharedAlloc<'static>>), SharedAlloc<'static>> =
        Vec::new_in(heap.shared());
    for row_res in lto_out.rows {
        match row_res {
            LtoRowResult::Cached { row, cache_key, .. } => {
                let cas_key = blaze_cas::Key(blaze_ids::ContentId(cache_key));
                if crate::store::TRUSTED_BUILDER
                    && ids.grain(walk.tabled(row)) == Some(crate::run_ids::Grain::Toolchain)
                    && let Some(base_key) = walk.key(row)
                    && let Ok(Some(held)) = lent.get(&cas_key)
                    && let Some(hdr) = decode_lto_scc_header(held.bytes)
                    && CodeView::read(hdr.record).is_ok_and(|v| v.positions() == 0)
                {
                    let sota_key = crate::own_process::sota_ptr_key(
                        walk.symbol(row).0,
                        base_key.0.0,
                        isa,
                        lto_machine_features,
                    );
                    if lent.uncommitted_bytes() > crate::store::plain_place::COMMIT_BYTES {
                        lent.commit().map_err(|why| {
                            box_err(ExportCliError::KeepStore { class: "public toolchain SOTA commit", why }, heap)
                        })?;
                    }
                    let (saved, _) = crate::own_process::save_sota_cas_public(lent, sota_key, hdr.record).map_err(|why| {
                        box_err(ExportCliError::KeepStore { class: "public toolchain SOTA code", why }, heap)
                    })?;
                    dep_typed_toolchain.push(saved);
                }
                if let Some(slot) = outcomes.get_mut(row) {
                    *slot = RowOutcome::LtoCached(cas_key);
                }
            }
            LtoRowResult::Inline(body) => {
                if crate::store::TRUSTED_BUILDER
                    && ids.grain(walk.tabled(body.row)) == Some(crate::run_ids::Grain::Toolchain)
                    && let Some(base_key) = walk.key(body.row)
                    && CodeView::read(body.record.as_slice()).is_ok_and(|v| v.positions() == 0)
                {
                    let sota_key = crate::own_process::sota_ptr_key(
                        walk.symbol(body.row).0,
                        base_key.0.0,
                        isa,
                        lto_machine_features,
                    );
                    if lent.uncommitted_bytes() > crate::store::plain_place::COMMIT_BYTES {
                        lent.commit().map_err(|why| {
                            box_err(ExportCliError::KeepStore { class: "public toolchain SOTA commit", why }, heap)
                        })?;
                    }
                    let (saved, _) =
                        crate::own_process::save_sota_cas_public(lent, sota_key, body.record.as_slice()).map_err(|why| {
                            box_err(ExportCliError::KeepStore { class: "public toolchain SOTA code", why }, heap)
                        })?;
                    dep_typed_toolchain.push(saved);
                }
                if let Some(slot) = outcomes.get_mut(body.row) {
                    *slot = RowOutcome::Lto {
                        record: body.record,
                        vtable_data: body.vtable_data,
                    };
                }
                for (tabled, name_bytes) in body.extra_declared {
                    extra_roots.push((None, tabled, name_bytes));
                }
            }
        }
    }
    for (declarer_row, tabled, name_bytes) in lto_out.extra_walk_instances {
        extra_roots.push((Some(declarer_row), tabled, name_bytes));
    }
    // LPT ordering for post-LTO discovered roots (largest generic instance name first,
    // deterministic tie-break by `(tabled, name_bytes, declarer_row)`, Rule 25).
    extra_roots.sort_unstable_by(|a, b| {
        b.2.len()
            .cmp(&a.2.len())
            .then_with(|| a.1.cmp(&b.1))
            .then_with(|| a.2.as_slice().cmp(b.2.as_slice()))
            .then_with(|| a.0.cmp(&b.0))
    });
    for (declarer_row, tabled, name_bytes) in extra_roots {
        let reached = match declarer_row {
            Some(parent) => walk.root_from::<RunError>(parent, (tabled, name_bytes.as_slice()), MOST_WALKED),
            None => walk.root::<RunError>((tabled, name_bytes.as_slice()), MOST_WALKED),
        };
        reached.map_err(|why| {
            box_err(
                ExportCliError::Walk { symbol: roots_entry.0, shown: owned_fmt(format_args!("{why}"), frame, heap.alloc()) },
                heap,
            )
        })?;
    }
    for item in lto_out.extra_walk_statics {
        walk.root_static::<RunError>(item, MOST_WALKED).map_err(|why| {
            box_err(
                ExportCliError::Walk { symbol: roots_entry.0, shown: owned_fmt(format_args!("{why}"), frame, heap.alloc()) },
                heap,
            )
        })?;
    }
    for item in lto_out.extra_walk_tls {
        walk.root_thread_local::<RunError>(item, MOST_WALKED).map_err(|why| {
            box_err(
                ExportCliError::Walk { symbol: roots_entry.0, shown: owned_fmt(format_args!("{why}"), frame, heap.alloc()) },
                heap,
            )
        })?;
    }
    maker.set_emit_mode(EmitMode::Full);
    unified.set_emit_mode(EmitMode::Full, None);
    let mut extra_walked = false;
    if *next_row < walk.len() {
        extra_walked = true;
        let extra_workers = if walk.len().saturating_sub(*next_row) >= EXPORT_PAR_MIN_MISSES {
            export_workers
        } else {
            0
        };
        let mut extra_in_mem_lir = InMemLirSlab::new_in(0, heap.shared());
        let mut extra_row_lir_keys: Vec<Option<[u8; 32]>, SharedAlloc<'static>> = Vec::new_in(heap.shared());
        walk_remaining_parallel(
            cx,
            clock,
            root,
            crates,
            sync_typed,
            dep_bzir_pool,
            shared_front,
            maker_procs,
            list,
            ids,
            builder,
            maker_entry,
            maker_start,
            extra_workers,
            root_count,
            walk,
            next_row,
            lent,
            codes,
            &mut extra_in_mem_lir,
            &mut extra_row_lir_keys,
            &mut pending_typed_batches,
            &mut pending_body_ir_puts,
            dep_typed_program,
            dep_typed_toolchain,
            maker,
            &mut unified,
            &mut verified,
            &mut edge_recorder,
            &mut scratch,
            outcomes,
            &mut counts.compiled,
            &mut counts.cached,
            &mut counts.unkeyed,
            &mut counts.stubs,
            top_stats,
            None,
            watch,
            bin_label,
            &mut row_scratch,
            frame,
            heap,
        )?;
        flush_worker_typed_batches(
            lent,
            &mut pending_typed_batches,
            dep_typed_program,
            dep_typed_toolchain,
            frame,
            heap,
        )?;
        flush_dep_body_ir_puts(
            lent,
            &mut pending_body_ir_puts,
            dep_typed_program,
            dep_typed_toolchain,
            frame,
            heap,
        )?;
        edge_recorder.save_into(
            lent,
            build_shape,
            *today.certificate.bytes(),
            closed_crates_digest,
            lto_producer_digest,
            dep_typed_program,
            frame,
            heap,
        )?;
    }
    drop(edge_recorder);
    drop(scratch);
    drop(row_scratch);
    drop(verified);
    drop(pending_typed_batches);
    drop(pending_body_ir_puts);
    let unified_stats = unified.stats();
    drop(unified);
    Ok(ExportLtoPhaseOut {
        lto_times,
        lto_bodies,
        lto_inlined,
        lto_hot_symbols,
        lto_profile_digest,
        lto_touched_keys,
        lto_touched_toolchain_any,
        persisted_inmem_lir,
        extra_walked,
        unified_stats,
    })
}

/// Detects whether any walked row or emitted code record references Rust thread-local storage and,
/// when present, emits the `Special::Getter` and `Special::Ender` runtime records into `codes`.
#[inline(never)]
fn detect_and_emit_tls_specials<D: blaze_core::Driver>(
    walk: &Walk<'_>,
    outcomes: &[RowOutcome],
    lent: &blaze_cas::plain::Lent<D, crate::store::plain_place::StoreAlloc>,
    codes: &mut HomeCodeStore<'_, D>,
    builder: &blaze_ladder::code_records::Builder,
    frame: &Frame,
    heap: &'static blaze_own::Heap,
) -> Result<Option<(CodeKey, CodeKey)>, CliError> {
    // Fast path: check `RowKind::ThreadLocal` across walked rows first (0 store reads!).
    let tls_getter_sym = blaze_ladder::symbols::tls_getter_symbol();
    let tls_desc_sym = blaze_ladder::symbols::tls_desc_symbol();
    let mut has_tls = (0..outcomes.len()).any(|row| walk.kind(row) == RowKind::ThreadLocal);
    if !has_tls {
        for (row, outcome) in outcomes.iter().enumerate() {
            if walk.kind(row) != RowKind::Instance {
                continue;
            }
            let symbol = walk.symbol(row);
            let rec_bytes = match outcome {
                RowOutcome::Keyed(key) => {
                    let entry_bytes = entry_of(&*codes, *key)
                        .map_err(|why| box_err(ExportCliError::Store { symbol: symbol.0, shown: owned_fmt(format_args!("{why}"), frame, heap.alloc()) }, heap))?
                        .ok_or_else(|| box_err(ExportCliError::MissingEntry { symbol: symbol.0 }, heap))?;
                    statics::entry_record(entry_bytes)
                        .map_err(|why| box_err(ExportCliError::Decode { symbol: symbol.0, what: "code entry", shown: owned_fmt(format_args!("{why}"), frame, heap.alloc()) }, heap))?
                }
                RowOutcome::Unkeyed(bytes) => statics::entry_record(bytes.as_slice())
                    .map_err(|why| box_err(ExportCliError::Decode { symbol: symbol.0, what: "code entry", shown: owned_fmt(format_args!("{why}"), frame, heap.alloc()) }, heap))?,
                RowOutcome::LirStub { .. } | RowOutcome::LirStubKeyed(_) => {
                    return Err(box_err(
                        ExportCliError::Decode {
                            symbol: symbol.0,
                            what: "unemitted LIR-only walk stub",
                            shown: owned_str("BLZLRS01 stub remained after all-crate LTO", heap.alloc()),
                        },
                        heap,
                    ));
                }
                RowOutcome::Lto { record, .. } => record.as_slice(),
                RowOutcome::LtoCached(cas_key) => {
                    let rec = lent
                        .get(cas_key)
                        .map_err(|why| box_err(ExportCliError::StoreRead { symbol: symbol.0, why }, heap))?
                        .ok_or_else(|| box_err(ExportCliError::MissingEntry { symbol: symbol.0 }, heap))?;
                    let hdr = decode_lto_scc_header(rec.bytes)
                        .ok_or_else(|| box_err(ExportCliError::Decode { symbol: symbol.0, what: "BLZOLT01 header", shown: owned_str("corrupt BLZOLT01 record", heap.alloc()) }, heap))?;
                    hdr.record
                }
                RowOutcome::UnbuiltStub(bytes) => bytes.as_slice(),
            };
            let view = CodeView::read(rec_bytes)
                .map_err(|why| box_err(ExportCliError::Decode { symbol: symbol.0, what: "code record", shown: owned_fmt(format_args!("{why}"), frame, heap.alloc()) }, heap))?;
            if code_touches_tls(&view, tls_getter_sym, tls_desc_sym) {
                has_tls = true;
                break;
            }
        }
    }

    // Emit TLS getter + ender special records into `codes` before borrowing `&codes` immutably.
    if has_tls {
        let getter = make_special(Special::Getter, builder, codes, heap.alloc()).map_err(|why| {
            box_err(
                ExportCliError::Special { what: "TLS getter", shown: owned_fmt(format_args!("{why:?}"), frame, heap.alloc()) },
                heap,
            )
        })?;
        let ender = make_special(Special::Ender, builder, codes, heap.alloc()).map_err(|why| {
            box_err(
                ExportCliError::Special { what: "TLS ender", shown: owned_fmt(format_args!("{why:?}"), frame, heap.alloc()) },
                heap,
            )
        })?;
        Ok(Some((getter.key, ender.key)))
    } else {
        Ok(None)
    }
}

/// Parallel `Cx::scope` chunk-stealing row assembly path with deterministic linear merge in exact
/// ascending `0..N` order (Rule 25).
#[inline(never)]
#[expect(clippy::too_many_arguments, reason = "parallel row assembly fans out across workers and merges into ProgramIn vectors")]
fn assemble_rows_parallel<'p, 'n>(
    cx: &Cx,
    workers: core::num::NonZeroU32,
    clock: &bstd::clock::Clock,
    root: &bstd::fs::Dir<bstd::fs::ReadWrite>,
    crates: run_names::RunCrates<'_>,
    walk: &Walk<'_>,
    maker: &Maker<'n, crate::run_ids::Runnable, SharedTyping<crate::engine_body_record::StoreTyped<'n>>>,
    records: &'n blaze_ladder::front2::source::Records<'n>,
    crate_names: &Map<[u8; 8], &str, FixedState, SharedAlloc<'static>>,
    assemble_inputs: &[AssembleRowInput<'p>],
    assemble_workers: usize,
    assemble_began: bstd::clock::Instant,
    watch: &(dyn blaze_screen::Watch + Sync),
    bin_label: &str,
    functions: &mut AVec<'static, Function<'p>>,
    symbol_names: &mut AVec<'static, (CodeSymbol, &'p str)>,
    data: &mut AVec<'static, Data<'p>>,
    seen_data: &mut Set<Target, FixedState, Alloc<'static>>,
    tls_count: &mut usize,
    export_bump: Bump<'p>,
    frame: &Frame,
    heap: &'static blaze_own::Heap,
) -> Result<(), CliError> {
    let _assemble_span = cx.span("export: parallel assemble");
    let shared = heap.shared();
    let inputs_slice = assemble_inputs;
    let row_count = inputs_slice.len();
    let dispatch_order = lpt_assemble_dispatch_order(inputs_slice, heap.alloc());
    let dispatch_slice = dispatch_order.as_slice();
    let format_symbols_in_workers = maker.program().is_none();
    let num_chunks = row_count.div_ceil(ASSEMBLE_CHUNK_SIZE);
    let worker_count = assemble_workers.min(num_chunks).max(1);
    let next = bstd::sync::CachePadded::new(core::sync::atomic::AtomicUsize::new(0));
    let next_ref = &next;
    let assemble_done = core::sync::atomic::AtomicUsize::new(0);
    let assemble_done_ref = &assemble_done;
    let assemble_last_ms = core::sync::atomic::AtomicU64::new(0);
    let assemble_last_ms_ref = &assemble_last_ms;
    let assemble_clock = clock;
    let assemble_bin = bin_label;
    let crate_names_ref = crate_names;

    let scope = cx.scope();
    scope.narrow_workers(workers, bstd::task::Class::Foreground);
    let mut handles = Vec::with_capacity_in(worker_count, shared);
    let est_per_worker = (row_count / worker_count).saturating_add(ASSEMBLE_CHUNK_SIZE);
    for _ in 0..worker_count {
        handles.push(scope.may_overlap(
            "export: assemble worker",
            4 << 20,
            move |wcx: &Cx| -> Result<_, core::convert::Infallible> {
                let worker_frame = match Frame::with_reserve(ASSEMBLE_WORKER_FRAME, bstd::mem::Tag::Other) {
                    Ok(f) => f,
                    Err(_) => return Ok(Err(AssembleWorkerError::Frame)),
                };
                let seen: &TreesSeen = worker_frame.alloc(TreesSeen::default());
                let worker_names = match run_names::names_in(
                    wcx,
                    root,
                    crates,
                    crate::job_texts::Procs::None,
                    seen,
                    &worker_frame,
                ) {
                    Ok(n) => n,
                    Err(_) => return Ok(Err(AssembleWorkerError::Worker("assemble worker names_in failed"))),
                };
                let mut row_frame = match Frame::with_reserve(ASSEMBLE_ROW_FRAME, bstd::mem::Tag::Other) {
                    Ok(f) => f,
                    Err(_) => return Ok(Err(AssembleWorkerError::Frame)),
                };
                let mut lib_paths: Map<ItemKey, Option<String<SharedAlloc<'static>>>, FixedState, SharedAlloc<'static>> =
                    Map::new(MapOpts { hasher: FixedState, alloc: shared, capacity: Some(256) });
                let mut pos_cache: Map<(ItemKey, u32), (u32, u32), FixedState, SharedAlloc<'static>> =
                    Map::new(MapOpts { hasher: FixedState, alloc: shared, capacity: Some(128) });
                let mut local: Vec<(usize, Result<AssembledRow<'p>, AssembleWorkerError>), SharedAlloc<'static>> =
                    Vec::with_capacity_in(est_per_worker, shared);

                while let Some((start, end)) = steal_next_batch(next_ref, ASSEMBLE_CHUNK_SIZE, row_count) {
                    if wcx.check().is_err() {
                        return Ok(Err(AssembleWorkerError::Worker("assemble worker cancelled or timed out")));
                    }
                    for slot_idx in start..end {
                        row_frame.reset();
                        if row_frame.committed() > ASSEMBLE_ROW_TRIM {
                            row_frame.trim(ASSEMBLE_ROW_KEEP);
                        }
                        let row_erased = Erased::new(&row_frame);
                        let Some(&row_idx) = dispatch_slice.get(slot_idx) else {
                            continue;
                        };
                        let Some(input) = inputs_slice.get(row_idx) else {
                            continue;
                        };
                        let res = assemble_one_row(
                            input,
                            format_symbols_in_workers,
                            worker_names.records,
                            crate_names_ref,
                            &mut lib_paths,
                            &mut pos_cache,
                            row_erased.handle(),
                            shared,
                        );
                        local.push((row_idx, res));
                    }
                    let chunk_n = end.saturating_sub(start);
                    let done_n = assemble_done_ref
                        .fetch_add(chunk_n, core::sync::atomic::Ordering::Relaxed)
                        .saturating_add(chunk_n);
                    if watch.paths() {
                        let now_ms = u64::try_from(
                            assemble_clock.now().since(assemble_began).unwrap_or_default().as_millis(),
                        )
                        .unwrap_or(u64::MAX);
                        let prev = assemble_last_ms_ref.load(core::sync::atomic::Ordering::Relaxed);
                        if now_ms >= prev.saturating_add(blaze_screen::RUN_EVERY_MS)
                            && assemble_last_ms_ref
                                .compare_exchange(
                                    prev,
                                    now_ms,
                                    core::sync::atomic::Ordering::AcqRel,
                                    core::sync::atomic::Ordering::Relaxed,
                                )
                                .is_ok()
                        {
                            report_build_activity(
                                watch,
                                "assembling",
                                assemble_bin,
                                Some((done_n.min(row_count), row_count)),
                                worker_count,
                                "records",
                                now_ms,
                            );
                        }
                    }
                }
                Ok(Ok(local))
            },
        ));
    }

    // When `maker.program()` was constructed during this run, format instance symbol names on
    // the coordinator thread CONCURRENTLY while the parallel workers decode/materialize records
    // and datums, preserving 100% bit-identical symbol names for trait/impl members and locals.
    if !format_symbols_in_workers {
        let mut sym_name_buf: AString<'_> = String::new_in(heap.alloc());
        let mut item_paths: Map<ItemKey, Option<&'p str>, FixedState, Alloc<'_>> =
            Map::new(MapOpts { hasher: FixedState, alloc: heap.alloc(), capacity: Some(row_count / 4) });
        let mut lib_paths: Map<ItemKey, Option<&'p str>, FixedState, Alloc<'_>> =
            Map::new(MapOpts { hasher: FixedState, alloc: heap.alloc(), capacity: Some(row_count / 8) });
        let mut sym_frame = Frame::with_reserve(16 << 20, bstd::mem::Tag::Other)
            .map_err(|_| box_err(ExportCliError::Frame, heap))?;
        for row in 0..row_count {
            if walk.kind(row) == RowKind::Instance {
                let symbol = walk.symbol(row);
                let tabled = walk.tabled(row);
                let sym_name = format_symbol_name_fast(
                    symbol,
                    tabled,
                    walk.name(row),
                    maker,
                    records,
                    crate_names,
                    &mut item_paths,
                    &mut lib_paths,
                    &mut sym_name_buf,
                    &mut sym_frame,
                    export_bump,
                );
                symbol_names.push((symbol, sym_name));
            }
        }
    }

    // Join all workers with panic isolation (Rule 20) and scatter results into exact `0..N` order.
    let mut assembled_slots: Vec<Option<Result<AssembledRow<'p>, AssembleWorkerError>>, SharedAlloc<'static>> =
        Vec::with_capacity_in(row_count, shared);
    for _ in 0..row_count {
        assembled_slots.push(None);
    }
    let mut infra_err: Option<AssembleWorkerError> = None;
    for handle in handles {
        match handle.join(cx) {
            Ok(Ok(part)) => {
                for (row_idx, res) in part {
                    let Some(slot) = assembled_slots.get_mut(row_idx) else {
                        infra_err.get_or_insert(AssembleWorkerError::Worker("assemble worker row index out of range"));
                        continue;
                    };
                    if slot.is_some() {
                        infra_err.get_or_insert(AssembleWorkerError::Worker("assemble worker duplicated row index"));
                        continue;
                    }
                    *slot = Some(res);
                }
            }
            Ok(Err(err)) => {
                if infra_err.is_none() {
                    infra_err = Some(err);
                }
            }
            Err(_) => {
                infra_err.get_or_insert(AssembleWorkerError::Worker("assemble worker task panicked or stopped"));
            }
        }
    }
    if scope.join(cx).is_err() {
        infra_err.get_or_insert(AssembleWorkerError::Worker("assemble worker scope join failed"));
    }
    if let Some(err) = infra_err {
        return Err(err.into_cli_error(heap));
    }

    // Fast deterministic linear merge in exact ascending `0..N` order (Rule 25).
    for (row_idx, slot) in assembled_slots.into_iter().enumerate() {
        let Some(res) = slot else {
            return Err(AssembleWorkerError::Worker("assemble worker missed row").into_cli_error(heap));
        };
        let assembled = res.map_err(|err| err.into_cli_error(heap))?;
        if let Some(name) = assembled.sym_name {
            let sym = inputs_slice.get(row_idx).map_or(CodeSymbol([0; 32]), |i| i.symbol);
            symbol_names.push((sym, export_bump.alloc_str(name.as_str())));
        }
        if let Some((sym, rec, tier)) = assembled.func {
            let view = match rec {
                AssembledRecord::Borrowed(v) => v,
                AssembledRecord::Materialized(bytes) => {
                    let copied: &'p [u8] = export_bump.alloc_slice_copy(bytes.as_slice());
                    CodeView::read(copied).map_err(|why| {
                        box_err(
                            ExportCliError::Materialize {
                                symbol: sym.0,
                                shown: owned_fmt(format_args!("read back: {why}"), frame, heap.alloc()),
                            },
                            heap,
                        )
                    })?
                }
            };
            functions.push(Function { symbol: sym, record: view, tier });
        }
        for d in assembled.datums {
            if seen_data.insert(d.target) {
                let words = export_bump.alloc_slice_copy(d.words.as_slice());
                let outside = export_bump.alloc_slice_copy(d.outside.as_slice());
                data.push(Data {
                    target: d.target,
                    bytes: d.bytes,
                    align: d.align,
                    words,
                    outside,
                    place: d.place,
                });
                if d.target.space == Space::Tls {
                    *tls_count += 1;
                }
            }
        }
    }
    Ok(())
}

/// Serial row assembly path for small binaries or single-worker invocations.
#[inline(never)]
#[expect(clippy::too_many_arguments, reason = "serial row assembly decodes and materializes rows directly into ProgramIn vectors")]
fn assemble_rows_serial<'p, 'n>(
    walk: &Walk<'_>,
    maker: &Maker<'n, crate::run_ids::Runnable, SharedTyping<crate::engine_body_record::StoreTyped<'n>>>,
    records: &'n blaze_ladder::front2::source::Records<'n>,
    crate_names: &Map<[u8; 8], &str, FixedState, SharedAlloc<'static>>,
    assemble_inputs: &[AssembleRowInput<'p>],
    assemble_began: bstd::clock::Instant,
    phases: &Phases,
    watch: &dyn blaze_screen::Watch,
    bin_label: &str,
    functions: &mut AVec<'static, Function<'p>>,
    symbol_names: &mut AVec<'static, (CodeSymbol, &'p str)>,
    data: &mut AVec<'static, Data<'p>>,
    seen_data: &mut Set<Target, FixedState, Alloc<'static>>,
    tls_count: &mut usize,
    export_bump: Bump<'p>,
    frame: &Frame,
    heap: &'static blaze_own::Heap,
) -> Result<(), CliError> {
    let mut sym_name_buf: AString<'_> = String::new_in(heap.alloc());
    let mut item_paths: Map<ItemKey, Option<&'p str>, FixedState, Alloc<'_>> =
        Map::new(MapOpts { hasher: FixedState, alloc: heap.alloc(), capacity: Some(assemble_inputs.len() / 4) });
    let mut lib_paths: Map<ItemKey, Option<&'p str>, FixedState, Alloc<'_>> =
        Map::new(MapOpts { hasher: FixedState, alloc: heap.alloc(), capacity: Some(assemble_inputs.len() / 8) });
    let mut sym_frame = Frame::with_reserve(16 << 20, bstd::mem::Tag::Other)
        .map_err(|_| box_err(ExportCliError::Frame, heap))?;

    for (row, input) in assemble_inputs.iter().enumerate() {
        if row.is_multiple_of(256) {
            let elapsed_ms = phases.since(assemble_began) / 1_000_000;
            report_build_activity(
                watch,
                "assembling",
                bin_label,
                Some((row, assemble_inputs.len())),
                1,
                "records",
                elapsed_ms,
            );
        }
        let symbol = input.symbol;
        if input.kind == RowKind::Instance {
            let sym_name = format_symbol_name_fast(
                symbol,
                input.tabled,
                walk.name(row),
                maker,
                records,
                crate_names,
                &mut item_paths,
                &mut lib_paths,
                &mut sym_name_buf,
                &mut sym_frame,
                export_bump,
            );
            symbol_names.push((symbol, sym_name));
        }
        match input.payload {
            AssemblePayload::LtoCached { raw_lto_bytes } => {
                let hdr = decode_lto_scc_header(raw_lto_bytes)
                    .ok_or_else(|| box_err(ExportCliError::Decode { symbol: symbol.0, what: "BLZOLT01 header", shown: owned_str("corrupt BLZOLT01 record", heap.alloc()) }, heap))?;
                let raw_view = CodeView::read(hdr.record)
                    .map_err(|why| box_err(ExportCliError::Decode { symbol: symbol.0, what: "LTO code record", shown: owned_fmt(format_args!("{why}"), frame, heap.alloc()) }, heap))?;
                let view = materialize_positionless(
                    symbol,
                    raw_view,
                    |item, site| records.source_position(item, site, heap.alloc()),
                    frame,
                    export_bump,
                    heap,
                )
                .map_err(|e| box_err(e, heap))?;
                functions.push(Function { symbol, record: view, tier: Tier::Optimized });
                hdr.each_vtable(|vtable_sym, datum_bytes| {
                    push_datum(
                        data,
                        seen_data,
                        tls_count,
                        Target { space: Space::Vtable, symbol: vtable_sym },
                        datum_bytes,
                        frame,
                        export_bump,
                        heap,
                    )
                })?;
            }
            AssemblePayload::LtoInline { record, vtable_data } => {
                let raw_view = CodeView::read(record)
                    .map_err(|why| box_err(ExportCliError::Decode { symbol: symbol.0, what: "LTO code record", shown: owned_fmt(format_args!("{why}"), frame, heap.alloc()) }, heap))?;
                let view = materialize_positionless(
                    symbol,
                    raw_view,
                    |item, site| records.source_position(item, site, heap.alloc()),
                    frame,
                    export_bump,
                    heap,
                )
                .map_err(|e| box_err(e, heap))?;
                functions.push(Function { symbol, record: view, tier: Tier::Optimized });
                for (vtable_sym, datum_bytes) in vtable_data.iter() {
                    push_datum(
                        data,
                        seen_data,
                        tls_count,
                        Target { space: Space::Vtable, symbol: *vtable_sym },
                        datum_bytes.as_slice(),
                        frame,
                        export_bump,
                        heap,
                    )?;
                }
            }
            AssemblePayload::UnbuiltStub { stub_bytes } => {
                let view = CodeView::read(stub_bytes)
                    .map_err(|why| box_err(ExportCliError::Decode { symbol: symbol.0, what: "stub code record", shown: owned_fmt(format_args!("{why}"), frame, heap.alloc()) }, heap))?;
                functions.push(Function { symbol, record: view, tier: Tier::Fast });
            }
            AssemblePayload::Entry { entry_bytes } => {
                let rec_bytes = statics::entry_record(entry_bytes)
                    .map_err(|why| box_err(ExportCliError::Decode { symbol: symbol.0, what: "code entry", shown: owned_fmt(format_args!("{why}"), frame, heap.alloc()) }, heap))?;
                match input.kind {
                    RowKind::Instance => {
                        let raw_view = CodeView::read(rec_bytes)
                            .map_err(|why| box_err(ExportCliError::Decode { symbol: symbol.0, what: "code record", shown: owned_fmt(format_args!("{why}"), frame, heap.alloc()) }, heap))?;
                        let view = materialize_positionless(
                            symbol,
                            raw_view,
                            |item, site| records.source_position(item, site, heap.alloc()),
                            frame,
                            export_bump,
                            heap,
                        )
                        .map_err(|e| box_err(e, heap))?;
                        functions.push(Function { symbol, record: view, tier: Tier::Fast });
                        statics::each_vtable_datum(
                            entry_bytes,
                            |vtable_sym, datum_bytes| {
                                push_datum(
                                    data,
                                    seen_data,
                                    tls_count,
                                    Target { space: Space::Vtable, symbol: vtable_sym },
                                    datum_bytes,
                                    frame,
                                    export_bump,
                                    heap,
                                )
                            },
                            |why| box_err(ExportCliError::Decode { symbol: symbol.0, what: "vtable entry", shown: owned_fmt(format_args!("{why}"), frame, heap.alloc()) }, heap),
                        )?;
                    }
                    RowKind::Static => {
                        push_datum(
                            data,
                            seen_data,
                            tls_count,
                            Target { space: Space::Static, symbol },
                            rec_bytes,
                            frame,
                            export_bump,
                            heap,
                        )?;
                        statics::each_vtable_datum(
                            entry_bytes,
                            |vtable_sym, datum_bytes| {
                                push_datum(
                                    data,
                                    seen_data,
                                    tls_count,
                                    Target { space: Space::Vtable, symbol: vtable_sym },
                                    datum_bytes,
                                    frame,
                                    export_bump,
                                    heap,
                                )
                            },
                            |why| box_err(ExportCliError::Decode { symbol: symbol.0, what: "vtable entry", shown: owned_fmt(format_args!("{why}"), frame, heap.alloc()) }, heap),
                        )?;
                    }
                    RowKind::ThreadLocal => {
                        push_datum(
                            data,
                            seen_data,
                            tls_count,
                            Target { space: Space::Tls, symbol },
                            rec_bytes,
                            frame,
                            export_bump,
                            heap,
                        )?;
                        statics::each_vtable_datum(
                            entry_bytes,
                            |vtable_sym, datum_bytes| {
                                push_datum(
                                    data,
                                    seen_data,
                                    tls_count,
                                    Target { space: Space::Vtable, symbol: vtable_sym },
                                    datum_bytes,
                                    frame,
                                    export_bump,
                                    heap,
                                )
                            },
                            |why| box_err(ExportCliError::Decode { symbol: symbol.0, what: "vtable entry", shown: owned_fmt(format_args!("{why}"), frame, heap.alloc()) }, heap),
                        )?;
                    }
                }
            }
        }
    }
    Ok(())
}

/// Phase 3 of `export_program`: pre-resolves store slices once on the coordinator, assembles
/// `ProgramIn` functions, datums, and symbol names (parallel or serial), and appends any TLS
/// getter/ender runtime records.
#[inline(never)]
#[expect(clippy::too_many_arguments, reason = "export assemble phase pre-resolves store slices and delegates to parallel or serial row assembly")]
fn assemble_export_rows<'p, 'n, D: blaze_core::Driver>(
    cx: &Cx,
    workers: core::num::NonZeroU32,
    clock: &bstd::clock::Clock,
    root: &bstd::fs::Dir<bstd::fs::ReadWrite>,
    crates: run_names::RunCrates<'_>,
    list: &blaze_world::crate_list::CrateList<'_>,
    walk: &Walk<'_>,
    maker: &Maker<'n, crate::run_ids::Runnable, SharedTyping<crate::engine_body_record::StoreTyped<'n>>>,
    records: &'n blaze_ladder::front2::source::Records<'n>,
    lent: &'p blaze_cas::plain::Lent<D, crate::store::plain_place::StoreAlloc>,
    codes: &'p HomeCodeStore<'_, D>,
    outcomes: &'p [RowOutcome],
    tls_keys: Option<(CodeKey, CodeKey)>,
    assemble_began: bstd::clock::Instant,
    phases: &Phases,
    watch: &(dyn blaze_screen::Watch + Sync),
    bin_label: &str,
    export_bump: Bump<'p>,
    frame: &Frame,
    heap: &'static blaze_own::Heap,
) -> Result<AssembledProgram<'p>, CliError> {
    let mut functions: AVec<'static, Function<'p>> = Vec::with_capacity_in(outcomes.len() + 2, heap.alloc());
    let mut symbol_names: AVec<'static, (CodeSymbol, &'p str)> = Vec::with_capacity_in(outcomes.len() + 2, heap.alloc());
    let crate_names = build_crate_name_map(list, heap.shared());
    let mut data: AVec<'static, Data<'p>> = Vec::new_in(heap.alloc());
    let mut seen_data: Set<Target, FixedState, Alloc<'static>> =
        Set::new(SetOpts { hasher: FixedState, alloc: heap.alloc(), capacity: Some(outcomes.len() / 4) });
    let mut tls_count = 0usize;

    let mut assemble_inputs: AVec<'_, AssembleRowInput<'p>> = Vec::with_capacity_in(outcomes.len(), heap.alloc());
    for (row, outcome) in outcomes.iter().enumerate() {
        let symbol = walk.symbol(row);
        let tabled = walk.tabled(row);
        let kind = walk.kind(row);
        let payload = match outcome {
            RowOutcome::LtoCached(cas_key) => {
                let rec = lent
                    .get(cas_key)
                    .map_err(|why| box_err(ExportCliError::StoreRead { symbol: symbol.0, why }, heap))?
                    .ok_or_else(|| box_err(ExportCliError::MissingEntry { symbol: symbol.0 }, heap))?;
                AssemblePayload::LtoCached { raw_lto_bytes: rec.bytes }
            }
            RowOutcome::Lto { record, vtable_data } => AssemblePayload::LtoInline {
                record: record.as_slice(),
                vtable_data: vtable_data.as_slice(),
            },
            RowOutcome::UnbuiltStub(stub_bytes) => AssemblePayload::UnbuiltStub { stub_bytes: stub_bytes.as_slice() },
            RowOutcome::Keyed(key) => {
                let entry_bytes = entry_of(codes, *key)
                    .map_err(|why| box_err(ExportCliError::Store { symbol: symbol.0, shown: owned_fmt(format_args!("{why}"), frame, heap.alloc()) }, heap))?
                    .ok_or_else(|| box_err(ExportCliError::MissingEntry { symbol: symbol.0 }, heap))?;
                AssemblePayload::Entry { entry_bytes }
            }
            RowOutcome::Unkeyed(bytes) => AssemblePayload::Entry { entry_bytes: bytes.as_slice() },
            RowOutcome::LirStub { .. } | RowOutcome::LirStubKeyed(_) => {
                return Err(box_err(
                    ExportCliError::Decode {
                        symbol: symbol.0,
                        what: "unemitted LIR-only walk stub",
                        shown: owned_str("BLZLRS01 stub remained at assemble time", heap.alloc()),
                    },
                    heap,
                ));
            }
        };
        assemble_inputs.push(AssembleRowInput { symbol, tabled, kind, payload });
    }

    let assemble_workers = usize::try_from(workers.get().min(cx.workers())).unwrap_or(1);
    if assemble_inputs.len() >= ASSEMBLE_PAR_MIN_ROWS && assemble_workers > 1 {
        assemble_rows_parallel(
            cx,
            workers,
            clock,
            root,
            crates,
            walk,
            maker,
            records,
            &crate_names,
            assemble_inputs.as_slice(),
            assemble_workers,
            assemble_began,
            watch,
            bin_label,
            &mut functions,
            &mut symbol_names,
            &mut data,
            &mut seen_data,
            &mut tls_count,
            export_bump,
            frame,
            heap,
        )?;
    } else {
        assemble_rows_serial(
            walk,
            maker,
            records,
            &crate_names,
            assemble_inputs.as_slice(),
            assemble_began,
            phases,
            watch,
            bin_label,
            &mut functions,
            &mut symbol_names,
            &mut data,
            &mut seen_data,
            &mut tls_count,
            export_bump,
            frame,
            heap,
        )?;
    }
    drop(assemble_inputs);
    drop(seen_data);

    let tls_runtime = match tls_keys {
        Some((getter_key, ender_key)) => {
            let tls_getter_sym = blaze_ladder::symbols::tls_getter_symbol();
            let tls_desc_sym = blaze_ladder::symbols::tls_desc_symbol();
            let tls_ender_sym = blaze_ladder::tls_index::tls_ender_symbol();
            for (sym, key, what, sym_name) in [
                (tls_getter_sym, getter_key, "TLS getter", "__blaze_tls_getter"),
                (tls_ender_sym, ender_key, "TLS ender", "__blaze_tls_ender"),
            ] {
                let entry_bytes = entry_of(codes, key)
                    .map_err(|why| box_err(ExportCliError::Store { symbol: sym.0, shown: owned_fmt(format_args!("{why}"), frame, heap.alloc()) }, heap))?
                    .ok_or_else(|| box_err(ExportCliError::MissingEntry { symbol: sym.0 }, heap))?;
                let rec_bytes = statics::entry_record(entry_bytes)
                    .map_err(|why| box_err(ExportCliError::Decode { symbol: sym.0, what, shown: owned_fmt(format_args!("{why}"), frame, heap.alloc()) }, heap))?;
                let view = CodeView::read(rec_bytes)
                    .map_err(|why| box_err(ExportCliError::Decode { symbol: sym.0, what, shown: owned_fmt(format_args!("{why}"), frame, heap.alloc()) }, heap))?;
                functions.push(Function { symbol: sym, record: view, tier: Tier::Fast });
                symbol_names.push((sym, sym_name));
            }
            Some(TlsRuntime { descriptor: tls_desc_sym, ender: tls_ender_sym })
        }
        None => None,
    };

    Ok(AssembledProgram { functions, symbol_names, data, tls_count, tls_runtime })
}

/// Phase 4 of `export_program`: links `program_in` for `platform` (attempting `O(|changed|)`
/// Mach-O delta patch-linking on macOS arm64 before full parallel linking) and encodes any
/// updated `BLZSLT01` slot table sidecar.
#[inline(never)]
#[expect(clippy::too_many_arguments, reason = "link phase joins platform, fs, output path, ProgramIn, worker budget, progress, and allocators")]
fn link_export_program(
    cx: &Cx,
    fs: &Fs,
    workers: core::num::NonZeroU32,
    clock: &bstd::clock::Clock,
    platform: Platform,
    output_path: &str,
    program_in: &ProgramIn<'_>,
    export_workers: usize,
    link_began: bstd::clock::Instant,
    phases: &Phases,
    watch: &(dyn blaze_screen::Watch + Sync),
    frame: &Frame,
    heap: &'static blaze_own::Heap,
) -> Result<LinkedExport, CliError> {
    watch.see(blaze_screen::Step::Began(blaze_screen::Stage::Linking));
    let link_progress = LinkProgress::new(watch, clock, phases.now(), platform);
    link_progress.maybe_emit("layout", 0, program_in.functions.len().max(1), export_workers.max(1), true);
    let export_runner = CliExportRunner {
        cx,
        workers,
        shared: heap.shared(),
        phases,
        began: link_began,
        progress: Some(link_progress),
    };
    let mut exe_bytes: AVec<'static, u8> = Vec::new_in(heap.alloc());
    let mut next_slot_table_bytes: Option<AVec<'static, u8>> = None;
    let mut skip_exe_write = false;
    let slot_path = (platform == Platform::MacosArm64).then(|| {
        let mut p =
            String::with_capacity_in(output_path.len().saturating_add(SLOTS_SIDECAR_SUFFIX.len()), heap.alloc());
        p.push_str(output_path);
        p.push_str(SLOTS_SIDECAR_SUFFIX);
        p
    });
    let (exported, link_times, delta_report) = if let Some(slot_path) = slot_path.as_ref() {
        let delta_runner = CliExportRunner {
            cx,
            workers,
            shared: heap.shared(),
            phases,
            began: link_began,
            progress: None,
        };
        let delta_attempt = try_macho_delta_link(
            cx,
            fs,
            output_path,
            slot_path.as_str(),
            program_in,
            frame,
            heap,
            &delta_runner,
        )?;
        match delta_attempt {
            MachoDeltaAttempt::Patched {
                bytes,
                exported,
                encoded_slots,
                patched_fns,
                total_fns,
                touched_pages,
            } => {
                skip_exe_write = patched_fns == 0 && touched_pages == 0;
                exe_bytes = bytes;
                next_slot_table_bytes = encoded_slots;
                (
                    exported,
                    ExportLinkTimes::default(),
                    DeltaLinkReport::Patched { patched_fns, total_fns, touched_pages },
                )
            }
            MachoDeltaAttempt::NeedFullLink { reason } => {
                let _link_span = cx.span("export: blaze_export::export_par");
                let (exported, link_times, maybe_slots) = blaze_export::export_par_with_slots(
                    program_in,
                    platform,
                    &mut exe_bytes,
                    heap.alloc(),
                    &export_runner,
                )
                .map_err(|error| box_err(ExportCliError::Export(error), heap))?;
                if let Some(slots) = maybe_slots {
                    let encoded = slots.encode(heap.alloc()).map_err(|why| {
                        box_err(
                            ExportCliError::Decode {
                                symbol: [0; 32],
                                what: "BLZSLT01 slot table encode",
                                shown: owned_fmt(format_args!("{why}"), frame, heap.alloc()),
                            },
                            heap,
                        )
                    })?;
                    next_slot_table_bytes = Some(encoded);
                }
                (exported, link_times, DeltaLinkReport::FullLink { reason })
            }
        }
    } else {
        let _link_span = cx.span("export: blaze_export::export_par");
        let (exported, link_times) =
            blaze_export::export_par(program_in, platform, &mut exe_bytes, heap.alloc(), &export_runner)
                .map_err(|error| box_err(ExportCliError::Export(error), heap))?;
        (exported, link_times, DeltaLinkReport::NotApplicable)
    };
    Ok(LinkedExport {
        exe_bytes,
        slot_path,
        next_slot_table_bytes,
        skip_exe_write,
        exported,
        link_times,
        delta_report,
    })
}

/// Seeds a fresh [`Walk`] with all entry/export roots in deterministic LPT order (largest generic
/// instance name first, tie-broken ascending by `(tabled, name)`, Rule 25) plus all Rust
/// `.init_array` / `__mod_init_func` initializer statics.
#[inline(never)]
fn seed_export_walk_roots(
    roots: &Roots<'_>,
    inits: &[(blaze_id::ItemKey, Option<u32>)],
    frame: &Frame,
    heap: &'static blaze_own::Heap,
) -> Result<(Walk<'static>, AVec<'static, InitStatic>), CliError> {
    let mut walk = Walk::new_in(heap.alloc());
    let mut root_order: AVec<'_, usize> = Vec::with_capacity_in(roots.len(), heap.alloc());
    for i in 0..roots.len() {
        root_order.push(i);
    }
    root_order.sort_unstable_by(|&a, &b| {
        let (ta, na) = roots.row(a);
        let (tb, nb) = roots.row(b);
        nb.len()
            .cmp(&na.len())
            .then_with(|| ta.cmp(&tb))
            .then_with(|| na.cmp(nb))
            .then_with(|| a.cmp(&b))
    });
    for &i in root_order.iter() {
        walk.root::<RunError>(roots.row(i), MOST_WALKED).map_err(|why| {
            box_err(
                ExportCliError::Walk { symbol: roots.entry.0, shown: owned_fmt(format_args!("{why}"), frame, heap.alloc()) },
                heap,
            )
        })?;
    }
    drop(root_order);
    let mut rust_inits: AVec<'static, InitStatic> = Vec::with_capacity_in(inits.len(), heap.alloc());
    for &(init_item, priority) in inits.iter() {
        let checker_item = blaze_ladder::front2::keys::checker_of(init_item);
        let init_sym = blaze_ladder::symbols::static_symbol(checker_item);
        walk.root_static::<RunError>(checker_item, MOST_WALKED).map_err(|why| {
            box_err(
                ExportCliError::Walk { symbol: init_sym.0, shown: owned_fmt(format_args!("{why}"), frame, heap.alloc()) },
                heap,
            )
        })?;
        rust_inits.push(InitStatic { symbol: init_sym, priority });
    }
    Ok((walk, rust_inits))
}

/// Loads any cross-run persisted `BPG1` PGO profile recorded by prior JIT runs under the
/// checkout-path-free `build_shape` key and roots both pointer and record in `dep_typed_program`.
#[inline(never)]
fn load_export_pgo<D: blaze_core::Driver>(
    lent: &blaze_cas::plain::Lent<D, crate::store::plain_place::StoreAlloc>,
    build_shape: blaze_ids::ContentId,
    dep_typed_program: &mut AVec<'_, blaze_cas::Key>,
    frame: &Frame,
    heap: &'static blaze_own::Heap,
) -> Result<Option<AVec<'static, u8>>, CliError> {
    let pgo_ptr_key = crate::pgo_store::pgo_ptr_key(build_shape);
    match crate::pgo_store::load_pgo(lent, &pgo_ptr_key) {
        Ok(Some((pgo_rec_key, pgo_bytes))) => {
            dep_typed_program.push(pgo_ptr_key);
            dep_typed_program.push(pgo_rec_key);
            let mut copied = Vec::with_capacity_in(pgo_bytes.len(), heap.alloc());
            copied.extend_from_slice(pgo_bytes);
            Ok(Some(copied))
        }
        Ok(None) => Ok(None),
        Err(why) => Err(box_err(ExportCliError::Pgo(why), heap)),
    }
}

/// Atomically publishes the linked executable (when modified) and optional `.blaze-slots` sidecar,
/// returning total I/O duration in nanoseconds.
#[inline(never)]
fn write_export_outputs(
    cx: &Cx,
    fs: &Fs,
    output_path: &str,
    linked: &LinkedExport,
    phases: &Phases,
    heap: &'static blaze_own::Heap,
) -> Result<u64, CliError> {
    let io_began = phases.now();
    if !linked.skip_exe_write {
        write_executable(cx, fs, output_path, linked.exe_bytes.as_slice(), heap)?;
    }
    if let (Some(slot_path), Some(slot_bytes)) = (linked.slot_path.as_ref(), linked.next_slot_table_bytes.as_ref()) {
        write_output_file(cx, fs, slot_path.as_str(), slot_bytes.as_slice(), false, heap)?;
    }
    Ok(phases.since(io_began))
}

/// Core whole-program reachability closure + `blaze_export::export` + atomic write.
#[expect(clippy::too_many_arguments, reason = "build pipeline entry: each argument one handle or selected option")]
fn export_program<'f>(
    cx: &Cx,
    mut standing: Standing<'f, '_>,
    picked: &run_package::Program<'f>,
    fs: &Fs,
    output_flag: Option<&str>,
    _target: BuildTarget,
    started_at: bstd::clock::Instant,
    stats: bool,
    phases: &mut Phases,
    watch: &(dyn blaze_screen::Watch + Sync),
) -> Result<ExportSummary<'f>, CliError> {
    let (frame, heap) = (standing.frame, standing.heap);
    let Some(platform) = host_platform() else {
        return Err(box_err(ExportCliError::UnsupportedHost, heap));
    };
    let output_path: &'f str = match output_flag {
        Some(path) => frame.alloc_str(path),
        None => picked.bin,
    };
    let export_frame = Frame::with_reserve(EXPORT_FRAME_RESERVE, bstd::mem::Tag::Other).map_err(|_| box_err(ExportCliError::Frame, heap))?;
    let export_erased = Erased::new(&export_frame);
    let export_bump = export_erased.bump();
    let alloc = export_bump.alloc();

    let erased = Erased::new(frame);
    let bump = erased.bump();

    watch.see(blaze_screen::Step::Began(blaze_screen::Stage::Crates));
    // Ensure the store is mapped before reading records: on a warm certificate hit, `engine_check`
    // skipped pool tasks and never triggered `Store::map_all`.
    standing.store.map_all(cx)?;
    let mut read = EngineRecords::new(heap.alloc());
    let seen = TreesSeen::default();
    let pack_dirs = SyncPackDirs::default();
    let root = standing.checkout;
    let lints = crate::lints::of_root(cx, root, frame)?;
    let mut facts = start_facts(&standing, fs, phases, lints);
    let answered = run_names::FromEngine { graph: standing.graph, names: standing.names };
    let at = run_names::program_row(cx, root, &answered, &mut *standing.store, &mut facts, picked.root, heap, frame).map_err(CliError::RunNames)?;
    let owner = run_names::Owner::At(at);
    let found = run_names::found_answered(cx, &answered, owner, &mut *standing.store, &mut facts.bodies, &mut read, heap, frame).map_err(CliError::RunNames)?;
    let program_found = found.program().ok_or_else(|| CliError::Start(StartError::NoProgram))?;
    let closure = program_found.closure_in(bump.alloc());

    // Native C image layout & C exports (returns `None` when the program links no C objects or
    // non-system libraries).
    let native_export = crate::engine_native::export_native_for(cx, &mut standing, &closure, watch, &export_frame, export_bump).map_err(|error| {
        let shown = owned_fmt(format_args!("{error}"), frame, heap.alloc());
        bstd::error::ignored(error, Ignore::KeptAsWords);
        box_err(ExportCliError::Native { shown }, heap)
    })?;

    watch.see(blaze_screen::Step::Began(blaze_screen::Stage::BodyIds));
    let list = found.list().ok_or_else(|| CliError::Start(StartError::NoProgram))?;
    let asked = crate::run_ids::Asked::default();
    let began_ids = phases.now();
    let ids = body_ids(cx, &mut standing, list, &asked, bump)?;
    let ids_ns = phases.since(began_ids);
    let ids_line = ids.line(&asked, ids_ns);
    let cert = crate::engine_start::body_ids_cert(standing.root, standing.scope);
    let workspace_id = crate::engine_start::workspace_anchor_id(list, heap.alloc());
    let build_shape = build_program_shape(picked, workspace_id, list.key(at));
    let ids_table = blaze_cas::Key(crate::run_ids::table_key(cert, standing.toolchain, &standing.tools).0);
    let today = crate::start_list::Today {
        certificate: crate::start_list::Certificate::of_answer(&standing),
        name: crate::start_list::ListName::of(&build_shape),
        tables: [ids_table, ids_table],
    };

    // `blaze export` produces a release native executable: use `[profile.release]` overflow and
    // panic settings (`OverflowChecks::Off` by default) so hot arithmetic loops compile without
    // per-add/sub panic branches and small helpers become pure leaves for bottom-up LTO inlining.
    let overflow = program::release_overflow(cx, root, frame)?;
    let panic_profile = program::release_profile_panic(cx, root, frame)?;
    let panic_ladder = blaze_ladder::panic_strategy::of_profile(panic_profile);
    let export_panic = match panic_profile {
        blaze_manifest::layout::panic::ProfilePanic::Unwind => Panic::Unwind,
        blaze_manifest::layout::panic::ProfilePanic::Abort => Panic::Abort,
    };
    let isa = crate::run_parent::isa().map_err(|why| box_err(ExportCliError::Builder(why), heap))?;
    let producer = standing.producers.get::<blaze_ids::producer::CodeBuilder>();
    let builder = crate::run_parent::builder_for(picked.edition, overflow, panic_ladder, producer, isa)
        .map_err(|why| box_err(ExportCliError::Builder(why), heap))?;

    let lent = standing.lent;
    let typed = crate::engine_body_record::TypedFrom { cx, lent, records: standing.records(), alloc: heap.alloc() };
    let env = &facts.fetch_env;
    let sdk = standing.sdk_for_procs();
    let probes = standing.probes_for_procs();
    let inputs = RunProcs { cx, root, snapshot: found.snapshot(), graph: standing.graph, env, sdk, probes, frame };
    let maker_procs = crate::job_texts::MadeOnce::new(|| inputs.make());
    let procs = crate::job_texts::Procs::ByNeed(&maker_procs);

    let scope_records = crate::front_load::ScopeRecords::new(found.snapshot(), blaze_world::crate_list::CrateGraph::len(list), heap);
    let crates = run_names::crates_of_by_need(cx, &found, owner, &mut *standing.store, &mut facts.bodies, &mut read, &scope_records, env, &pack_dirs, frame, heap).map_err(CliError::RunNames)?;
    let names = run_names::names_in(cx, root, crates, procs, &seen, frame).map_err(|why| CliError::RunNames(why.into()))?;

    watch.see(blaze_screen::Step::Began(blaze_screen::Stage::Roots));
    let export_items: &[blaze_id::ItemKey] = native_export.items.as_slice();
    let roots = run_roots(names.records, names.lang_crates, builder.settings.panic, export_items, names.frame, heap.alloc(), alloc).map_err(|why| {
        box_err(
            ExportCliError::Roots { shown: owned_fmt(format_args!("{why}"), frame, heap.alloc()) },
            heap,
        )
    })?;

    let entry = entry_of_roots(&roots);
    let personality = roots.head().personality;
    let maker_entry = match roots.shim() {
        Some(shim) => Some(shim.main.tabled),
        None => (!roots.is_empty()).then(|| roots.root(0).tabled),
    };
    let shared_front: SharedLazyFrontHandle =
        std::sync::Arc::new_in(SharedLazyFront::new_in(heap.shared()), heap.shared());
    let export_workers = usize::try_from(standing.workers.get().min(cx.workers()).saturating_sub(1))
        .unwrap_or(0)
        .min(crate::parallel_walk::MAX_WORKERS);

    let mut maker = Maker::of_roots(
        names,
        maker_entry,
        &roots,
        SharedTyping::new(typed.over(ids), &shared_front, heap.alloc()),
        &builder,
        Some(blaze_ladder::run::make_one::MakeWatch::silent()),
        heap.alloc(),
    );
    let mut codes = HomeCodeStore::new(lent);

    // Whole-program reachability closure from all roots (entry, C-called Rust exports, personality,
    // and Rust `.init_array` / `__mod_init_func` initializer statics). Seed roots in deterministic
    // LPT order so heavy roots launch at `t = 0 ms`.
    // Walk/scratch/edge tables live on `heap.alloc()` (not `export_frame`) so growing Vecs free
    // old buffers on reallocation and are reclaimed before linking.
    let (mut walk, rust_inits) = seed_export_walk_roots(&roots, native_export.inits.as_slice(), frame, heap)?;

    let mut scratch = Scratch::new_in(heap.alloc());
    let mut row_scratch = Frame::with_reserve(WALK_ROW_SCRATCH_FRAME, bstd::mem::Tag::Other)
        .map_err(|_| box_err(ExportCliError::Frame, heap))?;
    let mut outcomes: AVec<'_, RowOutcome> = Vec::new_in(heap.alloc());
    let mut dep_typed_program: AVec<'_, blaze_cas::Key> = Vec::new_in(heap.alloc());
    let mut dep_typed_toolchain: AVec<'_, blaze_cas::Key> = Vec::new_in(heap.alloc());
    let persisted_pgo = load_export_pgo(lent, build_shape, &mut dep_typed_program, frame, heap)?;
    let closed_crates_digest = crate::test_cache::closed_crates_digest_of_list(&builder, list, &ids, &standing.tools, heap.alloc());
    let export_verified_id = blaze_ids::ContentId::of(EXPORT_VERIFIED_DOMAIN, &today.name.id().0);
    let mut verified = crate::test_cache::VerifiedCache::new(heap.alloc());
    verified
        .load_split(lent, export_verified_id, *today.certificate.bytes(), closed_crates_digest)
        .map_err(|why| box_err(ExportCliError::VerifiedCache { at: "load", why }, heap))?;
    let mut counts = ExportWalkCounts::default();
    let root_count = walk.len();

    let lto_machine = blaze_ladder::run::make_one::export_lto::ExportLtoOpts::for_export(isa).machine;
    let lto_producer_digest = blaze_ladder::code_records::code_key(
        &blaze_ladder::code_records::KeyParts {
            symbol: CodeSymbol([0u8; 32]),
            body: blaze_ids::ContentId([0u8; 32]),
            ground: blaze_ids::ContentId([0u8; 32]),
        },
        &builder,
    )
    .0
    .0;
    let mut edge_recorder = WalkEdgeRecorder::load_in(
        lent,
        build_shape,
        *today.certificate.bytes(),
        closed_crates_digest,
        lto_producer_digest,
        &verified,
        &mut dep_typed_program,
        frame,
        heap.alloc(),
        heap,
    )?;
    let walk_lto_capture = Some((lto_machine, lto_producer_digest, EmitMode::LirOnly));
    if let Some((machine, _, _)) = walk_lto_capture {
        maker.enable_lto_lir_only(machine, heap.shared());
    }
    let sync_typed_export = crate::engine_body_record::SyncTypedFrom { records: standing.records(), ids: ids.lookup() };
    let dep_bzir_pool = DepBodyIrPool::new_in(heap.shared());
    let mut unified = ExportUnifiedState::new(
        sync_typed_export,
        crates.snapshot(),
        &dep_bzir_pool,
        &shared_front,
        names.records,
        builder,
        walk_lto_capture.map(|(m, _, _)| m),
        walk_lto_capture.map_or(EmitMode::Full, |(_, _, mode)| mode),
        heap.shared(),
    );

    let mut in_mem_lir = InMemLirSlab::new_in(MAX_INMEM_LIR_BYTES, heap.shared());
    let mut row_lir_keys: Vec<Option<[u8; 32]>, SharedAlloc<'static>> = Vec::new_in(heap.shared());
    let mut pending_typed_batches: Vec<crate::engine_body_record::WorkerTypedBatch, SharedAlloc<'static>> =
        Vec::new_in(heap.shared());
    let mut pending_body_ir_puts: Vec<crate::parallel_walk::NativeDepBodyIr, SharedAlloc<'static>> =
        Vec::new_in(heap.shared());

    let mut top_stats = stats.then(|| CompileTopStats::new_in(heap.shared()));
    let front_ns = phases.since(started_at);
    let mut next_row = 0usize;
    let walk_ns = run_export_walk_phase(
        cx,
        &env.clock,
        root,
        crates,
        sync_typed_export,
        &dep_bzir_pool,
        &shared_front,
        &maker_procs,
        list,
        &ids,
        &builder,
        maker_entry,
        roots.maker_start,
        export_workers,
        root_count,
        build_shape,
        &today,
        closed_crates_digest,
        export_verified_id,
        lto_producer_digest,
        walk_lto_capture,
        &mut walk,
        &mut next_row,
        lent,
        &mut codes,
        &mut in_mem_lir,
        &mut row_lir_keys,
        &mut pending_typed_batches,
        &mut pending_body_ir_puts,
        &mut dep_typed_program,
        &mut dep_typed_toolchain,
        &mut maker,
        &mut unified,
        &mut verified,
        &mut edge_recorder,
        &mut scratch,
        &mut outcomes,
        &mut counts,
        top_stats.as_mut(),
        phases,
        watch,
        picked.bin,
        &mut row_scratch,
        frame,
        heap,
    )?;

    let lto_began = phases.now();
    let lto_phase = run_export_lto_phase(
        cx,
        standing.workers,
        &env.clock,
        root,
        crates,
        sync_typed_export,
        &dep_bzir_pool,
        &shared_front,
        names.records,
        &maker_procs,
        list,
        &ids,
        &builder,
        isa,
        maker_entry,
        roots.maker_start,
        roots.entry,
        export_workers,
        root_count,
        build_shape,
        &today,
        closed_crates_digest,
        lto_producer_digest,
        lto_began,
        &mut walk,
        &mut next_row,
        lent,
        &mut codes,
        in_mem_lir,
        row_lir_keys,
        persisted_pgo,
        pending_typed_batches,
        pending_body_ir_puts,
        &mut dep_typed_program,
        &mut dep_typed_toolchain,
        &mut maker,
        unified,
        verified,
        edge_recorder,
        scratch,
        row_scratch,
        &mut outcomes,
        &mut counts,
        top_stats.as_mut(),
        phases,
        watch,
        picked.bin,
        frame,
        heap,
    )?;
    end_procs(cx, &maker_procs, standing.err, "build")?;
    let lto_ns = phases.since(lto_began);
    let link_began = phases.now();
    watch.see(blaze_screen::Step::Began(blaze_screen::Stage::Assembling));
    report_build_activity(
        watch,
        "assembling",
        picked.bin,
        Some((0, outcomes.len())),
        export_workers.max(1),
        "records",
        0,
    );

    let ids_line = crate::run_ids::IdsLine { read: asked.bodies(), folded: asked.reads(), ..ids_line };
    phases.run_names = Some(run_names::NamesRead::of(read.counts(), &seen).with_ids(ids_line));
    if let Some(why) = seen.refused() {
        return Err(CliError::RunNames(run_names::RunNamesError::Trees { why }));
    }

    let tls_keys = detect_and_emit_tls_specials(
        &walk,
        outcomes.as_slice(),
        lent,
        &mut codes,
        &builder,
        frame,
        heap,
    )?;

    // Commit and root any extra LTO-discovered, local LTO cache, or TLS special records BEFORE
    // `ProgramIn` borrows `&codes` and BEFORE `blaze_export::export_par()` runs, so a linker error
    // never discards them.
    if lent.needs_commit()
        || lto_phase.extra_walked
        || tls_keys.is_some()
        || lto_phase.persisted_inmem_lir > 0
        || !lto_phase.lto_touched_keys.is_empty()
        || lto_phase.lto_touched_toolchain_any
    {
        checkpoint_export_roots(
            lent,
            &today,
            builder.toolchain,
            &mut codes,
            &maker.typing().kept,
            dep_typed_program.as_slice(),
            dep_typed_toolchain.as_slice(),
            lto_phase.lto_touched_keys.as_slice(),
            heap,
        )?;
    }

    // Assemble `ProgramIn` functions and data: pre-resolve store slices once on the coordinator,
    // then fan out per-row `BLZOLT01`/entry decode, `CodeView::read`, `materialize_positionless`,
    // `DatumView` decode, and symbol formatting across `cx.scope()` chunk-stealing workers with
    // bounded per-worker frames and deterministic linear merge in exact `0..N` order (Rule 25).
    let assemble_began = phases.now();
    let assembled = assemble_export_rows(
        cx,
        standing.workers,
        &env.clock,
        root,
        crates,
        list,
        &walk,
        &maker,
        names.records,
        lent,
        &codes,
        outcomes.as_slice(),
        tls_keys,
        assemble_began,
        phases,
        watch,
        picked.bin,
        export_bump,
        frame,
        heap,
    )?;
    let edge_cache_hits = walk.edge_cache_hits();
    drop(walk);

    let lto_hot = lto_phase.lto_hot_symbols.len();
    let export_profile = (!lto_phase.lto_hot_symbols.is_empty()).then_some(Profile {
        digest: lto_phase.lto_profile_digest,
        hot: lto_phase.lto_hot_symbols.as_slice(),
    });
    let data_count = assembled.data.len();
    let tls_count = assembled.tls_count;
    let program_in = ProgramIn {
        name: picked.bin,
        functions: assembled.functions.as_slice(),
        data: assembled.data.as_slice(),
        entry,
        panic: export_panic,
        personality,
        tls: assembled.tls_runtime,
        profile: export_profile,
        natives: native_export.image.as_ref(),
        exports: native_export.exports.as_slice(),
        inits: rust_inits.as_slice(),
        bootstrap_init: None,
        symbol_names: assembled.symbol_names.as_slice(),
        producer: Some(concat!("blaze ", env!("CARGO_PKG_VERSION"))),
    };

    let assemble_ns = phases.since(assemble_began);
    let linked = link_export_program(
        cx,
        fs,
        standing.workers,
        &env.clock,
        platform,
        output_path,
        &program_in,
        export_workers,
        link_began,
        phases,
        watch,
        frame,
        heap,
    )?;

    // Release immutable borrows of `codes` and `outcomes`, reclaiming heap buffers before I/O,
    // and ensure any remaining store mutations are committed and rooted (Rule 3).
    drop(assembled);
    drop(outcomes);
    if lent.needs_commit() {
        checkpoint_export_roots(
            lent,
            &today,
            builder.toolchain,
            &mut codes,
            &maker.typing().kept,
            dep_typed_program.as_slice(),
            dep_typed_toolchain.as_slice(),
            lto_phase.lto_touched_keys.as_slice(),
            heap,
        )?;
    }
    drop(codes);

    let io_ns = write_export_outputs(cx, fs, output_path, &linked, phases, heap)?;
    let link_ns = phases.since(link_began);
    Ok(ExportSummary {
        output: output_path,
        exported: linked.exported,
        data_count,
        tls_count,
        compiled: counts.compiled,
        cached: counts.cached,
        edge_cache_hits,
        unkeyed: counts.unkeyed,
        stubs: counts.stubs,
        lto_bodies: lto_phase.lto_bodies,
        lto_inlined: lto_phase.lto_inlined,
        lto_hot,
        delta_report: linked.delta_report,
        phase_times: ExportPhaseTimes {
            front_ns,
            walk_ns,
            lto_ns,
            link_ns,
            lto_times: lto_phase.lto_times,
            assemble_ns,
            link_times: linked.link_times,
            io_ns,
        },
        shared_front_stats: shared_front.stats(),
        unified_stats: lto_phase.unified_stats,
        top_stats,
    })
}

/// Why an `-o` / `--output` path was rejected before writing.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum OutputPathIssue {
    Empty,
    IsDirectory,
    NoSeparator,
    InvalidFileName,
    FilesystemRoot,
    InvalidDirectory,
    DottedDirectory,
    ContainsNulOrTooLong,
}

impl fmt::Display for OutputPathIssue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            OutputPathIssue::Empty => f.write_str("output path is empty"),
            OutputPathIssue::IsDirectory => f.write_str("output path names a directory, not a file"),
            OutputPathIssue::NoSeparator => f.write_str("absolute output path has no separator"),
            OutputPathIssue::InvalidFileName => f.write_str("output file name is invalid"),
            OutputPathIssue::FilesystemRoot => f.write_str("cannot write directly into filesystem root `/`"),
            OutputPathIssue::InvalidDirectory => f.write_str("output directory is invalid"),
            OutputPathIssue::DottedDirectory => f.write_str("output directory contains empty or dotted segment"),
            OutputPathIssue::ContainsNulOrTooLong => f.write_str("path contains NUL or exceeds 4095 bytes"),
        }
    }
}

/// Splits an explicit or default output path into either a relative path beneath `fs.root()`
/// or an absolute `(parent_root, subdir_name, file_name)` triple for `fs.home(...)`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum OutputTarget<'a> {
    Relative(&'a str),
    Absolute { parent: &'a str, dir: &'a str, file: &'a str },
}

fn parse_output_target(raw: &str) -> Result<OutputTarget<'_>, OutputPathIssue> {
    if raw.is_empty() {
        return Err(OutputPathIssue::Empty);
    }
    if raw.ends_with('/') {
        return Err(OutputPathIssue::IsDirectory);
    }
    if raw.starts_with('/') {
        let Some((folder, file)) = raw.rsplit_once('/') else {
            return Err(OutputPathIssue::NoSeparator);
        };
        if file.is_empty() || file == "." || file == ".." {
            return Err(OutputPathIssue::InvalidFileName);
        }
        if folder.is_empty() {
            return Err(OutputPathIssue::FilesystemRoot);
        }
        let Some((parent, dir)) = folder.rsplit_once('/') else {
            return Err(OutputPathIssue::InvalidDirectory);
        };
        let parent = if parent.is_empty() { "/" } else { parent };
        if dir.is_empty() || dir == "." || dir == ".." {
            return Err(OutputPathIssue::DottedDirectory);
        }
        Ok(OutputTarget::Absolute { parent, dir, file })
    } else {
        let mut rel = raw;
        while let Some(rest) = rel.strip_prefix("./") {
            rel = rest;
        }
        if rel.is_empty() || rel == "." {
            return Err(OutputPathIssue::Empty);
        }
        Ok(OutputTarget::Relative(rel))
    }
}

/// Ensures the parent directory of `output_path` exists before zero-copy cloning a JIT launcher
/// directly into place.
fn ensure_output_parent_dir(cx: &Cx, fs: &Fs, output_path: &str, heap: &'static blaze_own::Heap) -> Result<(), CliError> {
    let target = parse_output_target(output_path).map_err(|why| {
        box_err(ExportCliError::BadOutputPath { path: owned_str(output_path, heap.alloc()), why }, heap)
    })?;
    match target {
        OutputTarget::Relative(rel) => {
            if let Some((parent, _)) = rel.rsplit_once('/') {
                let mut cur = blaze_own::String::with_capacity_in(parent.len(), cx.frame());
                for comp in parent.split('/') {
                    if comp.is_empty() || comp == "." {
                        continue;
                    }
                    if !cur.is_empty() {
                        cur.push('/');
                    }
                    cur.push_str(comp);
                    let p = Path::new(cur.as_str()).map_err(|e| box_err(ExportCliError::OutputPath(e), heap))?;
                    match fs.root().make_dir(cx, &p, Durable::No) {
                        Ok(_) => {}
                        Err(err) if err.kind == FsKind::Exists => {}
                        Err(err) => return Err(box_err(ExportCliError::WriteOutput(err), heap)),
                    }
                }
            }
        }
        OutputTarget::Absolute { parent, dir, .. } => {
            let dir_path = Path::new(dir).map_err(|e| box_err(ExportCliError::OutputPath(e), heap))?;
            let _ = fs.home(cx, parent, &dir_path).map_err(|e| box_err(ExportCliError::OutputHome(e), heap))?;
        }
    }
    Ok(())
}

/// Atomically publishes `bytes` to `output_path` through `bstd::fs`, optionally marking the file
/// executable (`0o755`) on real Unix hosts.
fn write_output_file(cx: &Cx, fs: &Fs, output_path: &str, bytes: &[u8], executable: bool, heap: &'static blaze_own::Heap) -> Result<(), CliError> {
    let target = parse_output_target(output_path).map_err(|why| {
        box_err(ExportCliError::BadOutputPath { path: owned_str(output_path, heap.alloc()), why }, heap)
    })?;
    match target {
        OutputTarget::Relative(rel) => {
            let path = Path::new(rel).map_err(|e| box_err(ExportCliError::OutputPath(e), heap))?;
            fs.root()
                .publish(cx, &path, Content::bytes(bytes), Durable::No)
                .map_err(|e| box_err(ExportCliError::WriteOutput(e), heap))?;
        }
        OutputTarget::Absolute { parent, dir, file } => {
            let dir_path = Path::new(dir).map_err(|e| box_err(ExportCliError::OutputPath(e), heap))?;
            let file_path = Path::new(file).map_err(|e| box_err(ExportCliError::OutputPath(e), heap))?;
            let out_dir = fs.home(cx, parent, &dir_path).map_err(|e| box_err(ExportCliError::OutputHome(e), heap))?;
            out_dir
                .publish(cx, &file_path, Content::bytes(bytes), Durable::No)
                .map_err(|e| box_err(ExportCliError::WriteOutput(e), heap))?;
        }
    }
    #[cfg(unix)]
    if executable && !cx.is_simulated() {
        chmod_executable(output_path, heap)?;
    }
    Ok(())
}

/// Atomically publishes `bytes` to `output_path` through `bstd::fs` and marks the resulting file
/// executable (`0o755`) on real Unix hosts.
fn write_executable(cx: &Cx, fs: &Fs, output_path: &str, bytes: &[u8], heap: &'static blaze_own::Heap) -> Result<(), CliError> {
    write_output_file(cx, fs, output_path, bytes, true, heap)
}

/// Reads an existing output file (executable or `.blaze-slots` sidecar) through `bstd::fs` into
/// `frame`. Returns `Ok(None)` ONLY when the file does not exist (`FsKind::NotFound`); invalid
/// paths, home errors, and real filesystem I/O errors are returned as typed [`CliError`]s
/// (Rule 3: never silently swallow I/O failures).
fn read_existing_output_file<'f>(
    cx: &Cx,
    fs: &Fs,
    path_str: &str,
    frame: &'f Frame,
    label: &'static str,
    heap: &'static blaze_own::Heap,
) -> Result<Option<bstd::mem::Bytes<'f>>, CliError> {
    let target = parse_output_target(path_str).map_err(|why| {
        box_err(ExportCliError::BadOutputPath { path: owned_str(path_str, heap.alloc()), why }, heap)
    })?;
    let mut bytes = bstd::mem::Bytes::new_in(frame, label);
    let read_res = match target {
        OutputTarget::Relative(rel) => {
            let path = Path::new(rel).map_err(|e| box_err(ExportCliError::OutputPath(e), heap))?;
            fs.root().read_all(cx, &path, &mut bytes)
        }
        OutputTarget::Absolute { parent, dir, file } => {
            let dir_path = Path::new(dir).map_err(|e| box_err(ExportCliError::OutputPath(e), heap))?;
            let file_path = Path::new(file).map_err(|e| box_err(ExportCliError::OutputPath(e), heap))?;
            let out_dir = fs.home(cx, parent, &dir_path).map_err(|e| box_err(ExportCliError::OutputHome(e), heap))?;
            out_dir.read_all(cx, &file_path, &mut bytes)
        }
    };
    match read_res {
        Ok(_) => Ok(Some(bytes)),
        Err(err) if err.kind == FsKind::NotFound => Ok(None),
        Err(err) => Err(box_err(ExportCliError::ReadOutput(err), heap)),
    }
}

enum MachoDeltaAttempt<'a> {
    Patched {
        bytes: AVec<'a, u8>,
        exported: Exported,
        encoded_slots: Option<AVec<'a, u8>>,
        patched_fns: usize,
        total_fns: usize,
        touched_pages: usize,
    },
    NeedFullLink {
        reason: DeltaSkipNote,
    },
}

/// Attempts an `O(|changed|)` incremental Mach-O delta patch-link against the previous executable
/// at `output_path` and its persisted `BLZSLT01` sidecar at `slot_path` (Rules 3, 21, 25).
/// Reads the baseline executable and sidecar into a local short-lived frame dropped on return so
/// fallback full links never retain duplicate image bytes in `export_frame`.
#[expect(clippy::too_many_arguments, reason = "delta link coordinator joins fs, output paths, ProgramIn, error frame, heap, and runner")]
fn try_macho_delta_link<R: ExportRunner>(
    cx: &Cx,
    fs: &Fs,
    output_path: &str,
    slot_path: &str,
    program_in: &ProgramIn<'_>,
    err_frame: &Frame,
    heap: &'static blaze_own::Heap,
    runner: &R,
) -> Result<MachoDeltaAttempt<'static>, CliError> {
    let _delta_span = cx.span("export: macho_delta_link");
    let alloc = heap.alloc();
    let delta_read_frame = Frame::with_reserve(DELTA_READ_FRAME_RESERVE, bstd::mem::Tag::Other)
        .map_err(|_| box_err(ExportCliError::Frame, heap))?;

    let Some(slot_raw) =
        read_existing_output_file(cx, fs, slot_path, &delta_read_frame, "BLZSLT01 slot table sidecar", heap)?
    else {
        return Ok(MachoDeltaAttempt::NeedFullLink { reason: DeltaSkipNote::NoBaseline });
    };
    let Some(prev_binary) =
        read_existing_output_file(cx, fs, output_path, &delta_read_frame, "previous Mach-O executable", heap)?
    else {
        return Ok(MachoDeltaAttempt::NeedFullLink { reason: DeltaSkipNote::NoBaseline });
    };
    if prev_binary.as_slice().is_empty() {
        return Ok(MachoDeltaAttempt::NeedFullLink { reason: DeltaSkipNote::NoBaseline });
    }

    let prev_slots = match SlotTable::decode(slot_raw.as_slice(), alloc) {
        Ok(table) => table,
        Err(err) => return Ok(MachoDeltaAttempt::NeedFullLink { reason: DeltaSkipNote::CorruptSidecar(err) }),
    };
    if !prev_slots.has_full_meta() {
        return Ok(MachoDeltaAttempt::NeedFullLink { reason: DeltaSkipNote::MissingSlotMeta });
    }

    let inputs_digest = blaze_export::program_delta_inputs_digest(program_in, alloc);
    if inputs_digest != prev_slots.inputs_digest() {
        return Ok(MachoDeltaAttempt::NeedFullLink { reason: DeltaSkipNote::InputsChanged });
    }

    let total_fns = program_in.functions.len();
    if u32::try_from(total_fns).ok() != Some(prev_slots.user_fn_count()) {
        return Ok(MachoDeltaAttempt::NeedFullLink { reason: DeltaSkipNote::FunctionSetChanged });
    }

    let mut seen_slots: AVec<'_, bool> = Vec::from_elem_in(false, prev_slots.slots().len(), alloc);
    let mut changed: AVec<'_, (CodeSymbol, CodeView<'_>)> = Vec::new_in(alloc);
    for f in program_in.functions {
        let Some(slot_idx) = prev_slots.slot_index(f.symbol) else {
            return Ok(MachoDeltaAttempt::NeedFullLink { reason: DeltaSkipNote::FunctionSetChanged });
        };
        let Some(meta) = prev_slots.slot_meta(slot_idx) else {
            return Ok(MachoDeltaAttempt::NeedFullLink { reason: DeltaSkipNote::MissingSlotMeta });
        };
        if !meta.is_user_fn {
            return Ok(MachoDeltaAttempt::NeedFullLink { reason: DeltaSkipNote::FunctionSetChanged });
        }
        let Some(seen) = seen_slots.get_mut(slot_idx) else {
            return Ok(MachoDeltaAttempt::NeedFullLink { reason: DeltaSkipNote::FunctionSetChanged });
        };
        if *seen {
            return Ok(MachoDeltaAttempt::NeedFullLink { reason: DeltaSkipNote::FunctionSetChanged });
        }
        *seen = true;
        if blaze_export::raw_record_digest(f.record.bytes()) != meta.record_digest {
            changed.push((f.symbol, f.record));
        }
    }

    let changed_len = changed.len();
    let exceeds_ratio = total_fns >= 64 && changed_len.saturating_mul(4) > total_fns;
    if changed_len > MACHO_DELTA_MAX_CHANGED_FNS || exceeds_ratio {
        return Ok(MachoDeltaAttempt::NeedFullLink {
            reason: DeltaSkipNote::TooManyChanged { changed: changed_len, total: total_fns },
        });
    }

    match blaze_export::export_par_macho_delta(
        prev_binary.as_slice(),
        &prev_slots,
        changed.as_slice(),
        alloc,
        runner,
    )
    .map_err(|error| box_err(ExportCliError::Export(error), heap))?
    {
        DeltaResult::RequiresFullLink(refusal) => {
            Ok(MachoDeltaAttempt::NeedFullLink { reason: DeltaSkipNote::Refused(refusal) })
        }
        DeltaResult::Patched { bytes, updated_slots, touched_pages } => {
            let exported = blaze_export::summarize_macho_delta(program_in, &updated_slots, bytes.as_slice())
                .map_err(|error| box_err(ExportCliError::Export(error), heap))?;
            if changed_len == 0 && touched_pages == 0 {
                // Zero-change warm hit: skip redundant sidecar encoding and release `bytes` immediately.
                return Ok(MachoDeltaAttempt::Patched {
                    bytes: Vec::new_in(alloc),
                    exported,
                    encoded_slots: None,
                    patched_fns: 0,
                    total_fns,
                    touched_pages: 0,
                });
            }
            let encoded_slots = updated_slots.encode(alloc).map_err(|why| {
                box_err(
                    ExportCliError::Decode {
                        symbol: [0; 32],
                        what: "BLZSLT01 slot table encode",
                        shown: owned_fmt(format_args!("{why}"), err_frame, heap.alloc()),
                    },
                    heap,
                )
            })?;
            Ok(MachoDeltaAttempt::Patched {
                bytes,
                exported,
                encoded_slots: Some(encoded_slots),
                patched_fns: changed_len,
                total_fns,
                touched_pages,
            })
        }
    }
}

/// Marks `output_path` executable (`0o755`) via safe `blaze_sys::posix` calls (`openat` + `fchmod`).
#[cfg(unix)]
fn chmod_executable(output_path: &str, heap: &'static blaze_own::Heap) -> Result<(), CliError> {
    use blaze_sys::posix::io::{CWD, OpenFlags, openat};
    use blaze_sys::posix::proc::change_mode;

    let bytes = output_path.as_bytes();
    let mut buf = [0u8; 4096];
    if bytes.len() >= buf.len() || bytes.contains(&0) {
        return Err(box_err(
            ExportCliError::BadOutputPath { path: owned_str(output_path, heap.alloc()), why: OutputPathIssue::ContainsNulOrTooLong },
            heap,
        ));
    }
    let Some(dst) = buf.get_mut(..bytes.len()) else {
        return Err(box_err(
            ExportCliError::BadOutputPath { path: owned_str(output_path, heap.alloc()), why: OutputPathIssue::ContainsNulOrTooLong },
            heap,
        ));
    };
    dst.copy_from_slice(bytes);
    let Some(with_nul) = buf.get(..=bytes.len()) else {
        return Err(box_err(
            ExportCliError::BadOutputPath { path: owned_str(output_path, heap.alloc()), why: OutputPathIssue::ContainsNulOrTooLong },
            heap,
        ));
    };
    let Ok(cstr) = core::ffi::CStr::from_bytes_with_nul(with_nul) else {
        return Err(box_err(
            ExportCliError::BadOutputPath { path: owned_str(output_path, heap.alloc()), why: OutputPathIssue::ContainsNulOrTooLong },
            heap,
        ));
    };
    let fd = openat(CWD, blaze_sys::Path::new(cstr), OpenFlags::READ.with(OpenFlags::CLOSE_ON_EXEC), 0).map_err(|errno| {
        box_err(ExportCliError::Chmod { path: owned_str(output_path, heap.alloc()), errno }, heap)
    })?;
    change_mode(fd.fd(), 0o755).map_err(|errno| {
        box_err(ExportCliError::Chmod { path: owned_str(output_path, heap.alloc()), errno }, heap)
    })?;
    Ok(())
}

struct StackBuf {
    buf: [u8; 64],
    len: usize,
}

impl StackBuf {
    fn new() -> Self {
        Self { buf: [0u8; 64], len: 0 }
    }

    fn as_str(&self) -> &str {
        core::str::from_utf8(&self.buf[..self.len]).unwrap_or("")
    }
}

impl fmt::Write for StackBuf {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        let bytes = s.as_bytes();
        let take = bytes.len().min(self.buf.len().saturating_sub(self.len));
        if let Some(dst) = self.buf.get_mut(self.len..self.len + take)
            && let Some(src) = bytes.get(..take)
        {
            dst.copy_from_slice(src);
            self.len += take;
        }
        Ok(())
    }
}

fn write_ms1(out: &mut impl fmt::Write, ns: u64) -> fmt::Result {
    let tenths = ns.saturating_add(50_000) / 100_000;
    write!(out, "{}.{}", tenths / 10, tenths % 10)
}

fn write_kb1(out: &mut impl fmt::Write, bytes: u64) -> fmt::Result {
    let tenths = bytes.saturating_mul(10).saturating_add(512) / 1024;
    write!(out, "{}.{}", tenths / 10, tenths % 10)
}

fn format_time_col(lower_ns: u64, build_ns: u64, emit_ns: u64) -> StackBuf {
    use core::fmt::Write as _;
    let total = lower_ns.saturating_add(build_ns).saturating_add(emit_ns);
    let mut buf = StackBuf::new();
    let _ = write_ms1(&mut buf, total);
    let _ = buf.write_str("ms (");
    let _ = write_ms1(&mut buf, lower_ns);
    let _ = buf.write_str("/");
    let _ = write_ms1(&mut buf, build_ns);
    let _ = buf.write_str("/");
    let _ = write_ms1(&mut buf, emit_ns);
    let _ = buf.write_str(")");
    buf
}

/// Formats the per-phase wall-clock summary line (and optional peak RSS / footprint in MiB).
fn format_build_phases_line(
    out: &mut impl fmt::Write,
    phase_times: ExportPhaseTimes,
    total_ns: u64,
    peak_rss_bytes: Option<u64>,
) {
    let front_ms = phase_times.front_ns / 1_000_000;
    let walk_ms = phase_times.walk_ns / 1_000_000;
    let lto_ms = phase_times.lto_ns / 1_000_000;
    let link_ms = phase_times.link_ns / 1_000_000;
    let total_ms = total_ns / 1_000_000;
    let _ = write!(
        out,
        "build phases: front={front_ms}ms walk={walk_ms}ms lto={lto_ms}ms link={link_ms}ms total={total_ms}ms"
    );
    if let Some(bytes) = peak_rss_bytes {
        let mb_tenths = bytes.saturating_mul(10).saturating_add(512 * 1024) / (1024 * 1024);
        let _ = write!(out, " peak_rss_mb={}.{}", mb_tenths / 10, mb_tenths % 10);
    }
}

/// Formats fine-grained LTO sub-phase wall times and cache hit counters for `--stats`.
fn format_lto_phases_line(out: &mut impl fmt::Write, t: ExportLtoTimes) {
    let bfs_ms = t.bfs_ns / 1_000_000;
    let pgo_ms = t.pgo_ns / 1_000_000;
    let inline_ms = t.inline_ns / 1_000_000;
    let prep_ms = t.prep_ns / 1_000_000;
    let emit_ms = t.emit_ns / 1_000_000;
    let lir_total = t.lir_hits.saturating_add(t.lir_misses);
    let emit_total = t.emit_hits.saturating_add(t.emit_misses);
    let _ = write!(
        out,
        "lto phases: bfs={bfs_ms}ms pgo={pgo_ms}ms inline={inline_ms}ms prep={prep_ms}ms emit={emit_ms}ms (lir_hit={}/{lir_total} emit_hit={}/{emit_total})",
        t.lir_hits, t.emit_hits
    );
}

/// Formats fine-grained link/Mach-O/ELF export sub-phase wall times for `--stats`.
fn format_link_phases_line(out: &mut impl fmt::Write, assemble_ns: u64, t: ExportLinkTimes, io_ns: u64) {
    let assemble_ms = assemble_ns / 1_000_000;
    let eh_room_ms = t.eh_room_ns / 1_000_000;
    let order_ms = t.order_ns / 1_000_000;
    let fold_ms = t.fold_ns / 1_000_000;
    let reloc_ms = t.reloc_ns / 1_000_000;
    let fixups_ms = t.fixups_ns / 1_000_000;
    let eh_ms = t.eh_sections_ns / 1_000_000;
    let write_ms = t.write_ns / 1_000_000;
    let uuid_ms = t.uuid_ns / 1_000_000;
    let sign_ms = t.sign_ns / 1_000_000;
    let io_ms = io_ns / 1_000_000;
    let _ = write!(
        out,
        "link phases: assemble={assemble_ms}ms eh_room={eh_room_ms}ms order={order_ms}ms fold={fold_ms}ms reloc={reloc_ms}ms fixups={fixups_ms}ms eh={eh_ms}ms write={write_ms}ms uuid={uuid_ms}ms sign={sign_ms}ms io={io_ms}ms"
    );
}

/// Formats the top-10 slowest and top-10 largest compiled function tables for `--stats`.
fn format_top_fn_tables(out: &mut impl fmt::Write, top: &CompileTopStats) {
    if !top.slowest.is_empty() {
        let _ = writeln!(out, "build top-{TOP_FN_LIMIT} slowest compiled fns:");
        let _ = writeln!(
            out,
            "  {:>2}  {:<30}  {:>8}  {:>6}  {:>12}  {}",
            "#", "total_ms (lower/build/emit)", "insts", "blocks", "frame_est_kb", "fn"
        );
        for (idx, entry) in top.slowest.iter().enumerate() {
            let time_buf = format_time_col(entry.lower_ns, entry.build_ns, entry.emit_ns);
            let mut kb_buf = StackBuf::new();
            let _ = write_kb1(&mut kb_buf, entry.frame_estimate);
            let _ = writeln!(
                out,
                "  {:>2}  {:<30}  {:>8}  {:>6}  {:>12}  {}",
                idx + 1,
                time_buf.as_str(),
                entry.insts,
                entry.blocks,
                kb_buf.as_str(),
                entry.name.as_str()
            );
        }
    }
    if !top.largest.is_empty() {
        let _ = writeln!(out, "build top-{TOP_FN_LIMIT} largest compiled fns (by LIR insts / frame_estimate):");
        let _ = writeln!(
            out,
            "  {:>2}  {:>8}  {:>6}  {:>12}  {:<30}  {}",
            "#", "insts", "blocks", "frame_est_kb", "total_ms (lower/build/emit)", "fn"
        );
        for (idx, entry) in top.largest.iter().enumerate() {
            let time_buf = format_time_col(entry.lower_ns, entry.build_ns, entry.emit_ns);
            let mut kb_buf = StackBuf::new();
            let _ = write_kb1(&mut kb_buf, entry.frame_estimate);
            let _ = writeln!(
                out,
                "  {:>2}  {:>8}  {:>6}  {:>12}  {:<30}  {}",
                idx + 1,
                entry.insts,
                entry.blocks,
                kb_buf.as_str(),
                time_buf.as_str(),
                entry.name.as_str()
            );
        }
    }
}

/// Prints the concise one-line summary to `out`, and detailed metrics to `err` when `--stats` is set.
fn print_summary(
    cx: &Cx,
    summary: &ExportSummary<'_>,
    wall_ns: u64,
    stats: bool,
    out: &Out,
    err: &Out,
    frame: &Frame,
) -> Result<(), CliError> {
    let wall_ms = wall_ns / 1_000_000;
    let erased = Erased::new(frame);
    let mut summary_line = String::new_in(erased.handle());
    {
        use core::fmt::Write as _;
        let _ = write!(
            summary_line,
            "built {} ({} bytes, {} functions",
            summary.output, summary.exported.len, summary.exported.functions
        );
        if summary.stubs > 0 {
            let _ = write!(summary_line, ", {} stubs", summary.stubs);
        }
        let _ = write!(summary_line, ", {} data", summary.data_count);
        if summary.tls_count > 0 {
            let _ = write!(summary_line, ", {} tls", summary.tls_count);
        }
        if let DeltaLinkReport::Patched { patched_fns, total_fns, touched_pages } = summary.delta_report {
            let _ = write!(
                summary_line,
                ", patched {patched_fns}/{total_fns} functions, {touched_pages} pages re-signed"
            );
        }
        let _ = write!(summary_line, ", {wall_ms} ms)");
    }
    out.line(cx, format_args!("{}", summary_line.as_str()))?;
    if stats {
        let mut report = String::new_in(erased.handle());
        let _ = summary.exported.report(&mut report);
        for line in report.as_str().lines() {
            err.line(cx, format_args!("build: {line}"))?;
        }
        err.line(
            cx,
            format_args!(
                "build stats: functions={} folded={} stubs={} data={} tls={} compiled={} cached={} edge_hits={} unkeyed={} lto={} inlined={} hot={} bytes={} wall={}ms",
                summary.exported.functions,
                summary.exported.folded,
                summary.stubs,
                summary.data_count,
                summary.tls_count,
                summary.compiled,
                summary.cached,
                summary.edge_cache_hits,
                summary.unkeyed,
                summary.lto_bodies,
                summary.lto_inlined,
                summary.lto_hot,
                summary.exported.len,
                wall_ms
            ),
        )?;
        let peak_rss_bytes = (!cx.is_simulated())
            .then(blaze_core::own_footprint)
            .flatten()
            .map(|(_, most)| most);
        let mut phase_line = String::new_in(erased.handle());
        format_build_phases_line(&mut phase_line, summary.phase_times, wall_ns, peak_rss_bytes);
        err.line(cx, format_args!("{}", phase_line.as_str()))?;
        let mut lto_line = String::new_in(erased.handle());
        format_lto_phases_line(&mut lto_line, summary.phase_times.lto_times);
        err.line(cx, format_args!("{}", lto_line.as_str()))?;
        let mut link_line = String::new_in(erased.handle());
        format_link_phases_line(
            &mut link_line,
            summary.phase_times.assemble_ns,
            summary.phase_times.link_times,
            summary.phase_times.io_ns,
        );
        err.line(cx, format_args!("{}", link_line.as_str()))?;
        match summary.delta_report {
            DeltaLinkReport::NotApplicable => {}
            DeltaLinkReport::Patched { patched_fns, total_fns, touched_pages } => {
                err.line(
                    cx,
                    format_args!("link delta: patched {patched_fns}/{total_fns} functions, {touched_pages} pages re-signed"),
                )?;
            }
            DeltaLinkReport::FullLink { reason } => {
                err.line(cx, format_args!("link delta: full-link ({reason})"))?;
            }
        }
        let sf = summary.shared_front_stats;
        if sf.head_hits
            + sf.head_misses
            + sf.pure_const_hits
            + sf.pure_const_misses
            + sf.typed_hits
            + sf.typed_misses
            + sf.poly_usage_hits
            + sf.poly_usage_misses
            + sf.poly_generic_calls
            > 0
        {
            err.line(
                cx,
                format_args!(
                    "build shared-front: heads={}/{} (puts={}) const_bits={}/{} pure_consts={}/{} pure_statics={}/{} members={}/{} typed={}/{} (puts={}) poly_usage={}/{} (puts={}) poly_canon={}/{}",
                    sf.head_hits,
                    sf.head_hits + sf.head_misses,
                    sf.head_puts,
                    sf.const_bit_hits,
                    sf.const_bit_hits + sf.const_bit_misses,
                    sf.pure_const_hits,
                    sf.pure_const_hits + sf.pure_const_misses,
                    sf.pure_static_hits,
                    sf.pure_static_hits + sf.pure_static_misses,
                    sf.member_index_hits,
                    sf.member_index_hits + sf.member_index_misses,
                    sf.typed_hits,
                    sf.typed_hits + sf.typed_misses,
                    sf.typed_puts,
                    sf.poly_usage_hits,
                    sf.poly_usage_hits + sf.poly_usage_misses,
                    sf.poly_usage_puts,
                    sf.poly_canonicalized_calls,
                    sf.poly_generic_calls,
                ),
            )?;
        }
        let us = summary.unified_stats;
        if us.unified_hits + us.legacy_fallback > 0 {
            err.line(
                cx,
                format_args!(
                    "build unified-ir: hits={} legacy_fallback={}",
                    us.unified_hits, us.legacy_fallback
                ),
            )?;
        }
        if let Some(top) = summary.top_stats.as_ref() {
            let mut tables = String::new_in(erased.handle());
            format_top_fn_tables(&mut tables, top);
            for line in tables.as_str().lines() {
                err.line(cx, format_args!("{line}"))?;
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use blaze_code::datum::{Datum, OWN_DATUM, Place as DatumPlace};
    use blaze_code::record::{CodeRecord, CodeView, PositionField, PositionPart, PositionRow, Space, Symbol as CodeSymbol, Target};
    use blaze_own::Erased;
    use bstd::mem::Frame;

    use super::*;

    #[test]
    fn select_build_mode_requires_explicit_jit_or_aot_and_refuses_both_or_neither() {
        assert_eq!(select_build_mode(BuildTarget::Native, true, false, false).expect("--jit"), BuildMode::JitOnCall);
        assert_eq!(select_build_mode(BuildTarget::Native, false, true, false).expect("--aot"), BuildMode::StandaloneAot);
        assert_eq!(select_build_mode(BuildTarget::Native, false, true, true).expect("--aot --release"), BuildMode::StandaloneAot);
        assert!(matches!(
            select_build_mode(BuildTarget::Native, true, true, false),
            Err(CliError::Usage(msg)) if msg.contains("not both")
        ));
        assert!(matches!(
            select_build_mode(BuildTarget::Native, false, false, false),
            Err(CliError::Usage(msg)) if msg.contains("--jit") && msg.contains("--aot")
        ));
        assert!(matches!(
            select_build_mode(BuildTarget::Native, false, false, true),
            Err(CliError::Usage(msg)) if msg.contains("--release") && msg.contains("--aot")
        ));
    }

    #[test]
    fn parse_output_target_handles_relative_and_absolute_paths() {
        assert_eq!(parse_output_target("hello"), Ok(OutputTarget::Relative("hello")));
        assert_eq!(parse_output_target("./hello"), Ok(OutputTarget::Relative("hello")));
        assert_eq!(parse_output_target("././out/hello"), Ok(OutputTarget::Relative("out/hello")));
        assert_eq!(
            parse_output_target("/tmp/hello"),
            Ok(OutputTarget::Absolute { parent: "/", dir: "tmp", file: "hello" })
        );
        assert_eq!(
            parse_output_target("/tmp/blaze-out/mybin"),
            Ok(OutputTarget::Absolute { parent: "/tmp", dir: "blaze-out", file: "mybin" })
        );
        assert!(parse_output_target("").is_err());
        assert!(parse_output_target("dir/").is_err());
        assert!(parse_output_target("/").is_err());
        assert!(parse_output_target("/mybin").is_err());
    }

    #[test]
    fn materialize_positionless_patches_line_and_column_slots() {
        let frame = Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("frame");
        let erased = Erased::new(&frame);
        let bump = erased.bump();
        let alloc = bump.alloc();
        let heap = blaze_own::testing::heap();

        let mut rec = CodeRecord::new_in(alloc);
        rec.code.extend_from_slice(&0xD65F_03C0u32.to_le_bytes()); // ret
        rec.relro.extend_from_slice(&[0u8; 8]);
        rec.positions.push(PositionRow {
            part: PositionPart::Relro,
            at: 0,
            field: PositionField::Line,
            item: 0x1234,
            site: 10,
        });
        rec.positions.push(PositionRow {
            part: PositionPart::Relro,
            at: 4,
            field: PositionField::Col,
            item: 0x1234,
            site: 10,
        });
        let sealed = rec.seal().expect("seal");
        let mut encoded = Vec::new_in(alloc);
        sealed.encode(&mut encoded);
        let raw_view = CodeView::read(encoded.as_slice()).expect("read");
        assert_eq!(raw_view.positions(), 2);

        let mut calls = 0usize;
        let sym = CodeSymbol::of_name("test_pos");
        let materialized = materialize_positionless(
            sym,
            raw_view,
            |item, site| {
                calls += 1;
                assert_eq!(item, ItemKey(0x1234));
                assert_eq!(site, 10);
                Ok((42, 7))
            },
            &frame,
            bump,
            heap,
        )
        .expect("materialize");

        assert_eq!(calls, 1, "adjacent position rows at the same site reuse the lookup");
        assert_eq!(materialized.positions(), 0);
        assert_eq!(&materialized.relro()[0..4], &42u32.to_le_bytes());
        assert_eq!(&materialized.relro()[4..8], &7u32.to_le_bytes());
    }

    #[test]
    fn datum_to_export_converts_words_and_places() {
        let frame = Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("frame");
        let erased = Erased::new(&frame);
        let bump = erased.bump();
        let alloc = bump.alloc();
        let heap = blaze_own::testing::heap();

        let mut d = Datum::new_in(DatumPlace::Writable, 3, alloc);
        d.bytes.extend_from_slice(&[0u8; 16]);
        let func_target = Target { space: Space::Func, symbol: CodeSymbol::of_name("f") };
        let idx = d.target(func_target);
        d.words.push(blaze_code::record::Word { at: 0, target: OWN_DATUM, addend: 8 });
        d.words.push(blaze_code::record::Word { at: 8, target: idx, addend: 0 });
        let sealed = d.seal().expect("seal");
        let mut bytes = Vec::new_in(alloc);
        sealed.encode(&mut bytes);
        let view = DatumView::read(bytes.as_slice()).expect("read");

        let target = Target { space: Space::Static, symbol: CodeSymbol::of_name("S") };
        let exported = datum_to_export(target, &view, bump, heap).expect("convert");
        assert_eq!(exported.target, target);
        assert_eq!(exported.align, 8);
        assert_eq!(exported.place, DataPlace::Writable);
        assert_eq!(exported.words.len(), 2);
        assert_eq!(exported.words[0], DataWord { at: 0, target: None, addend: 8 });
        assert_eq!(exported.words[1], DataWord { at: 8, target: Some(func_target), addend: 0 });
    }

    #[test]
    fn code_touches_tls_detects_space_tls_and_getter() {
        let frame = Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("frame");
        let erased = Erased::new(&frame);
        let alloc = erased.handle();
        let getter = CodeSymbol::of_name("tls_getter");
        let desc = CodeSymbol::of_name("tls_desc");

        let mut plain = CodeRecord::new_in(alloc);
        plain.code.extend_from_slice(&0xD65F_03C0u32.to_le_bytes());
        let mut plain_bytes = Vec::new_in(alloc);
        plain.seal().expect("seal").encode(&mut plain_bytes);
        let plain_view = CodeView::read(plain_bytes.as_slice()).expect("read");
        assert!(!code_touches_tls(&plain_view, getter, desc));

        let mut with_tls = CodeRecord::new_in(alloc);
        with_tls.code.extend_from_slice(&0xD65F_03C0u32.to_le_bytes());
        with_tls.target(Target { space: Space::Tls, symbol: CodeSymbol::of_name("var") });
        let mut tls_bytes = Vec::new_in(alloc);
        with_tls.seal().expect("seal").encode(&mut tls_bytes);
        let tls_view = CodeView::read(tls_bytes.as_slice()).expect("read");
        assert!(code_touches_tls(&tls_view, getter, desc));
    }

    #[test]
    fn build_program_shape_is_disjoint_from_run_and_across_workspaces() {
        let app_a = run_package::Program {
            package: "app",
            bin: "app",
            manifest: "Cargo.toml",
            root: "src/main.rs",
            edition: "2024",
        };
        let app_b = run_package::Program {
            package: "app-b",
            bin: "app-b",
            manifest: "Cargo.toml",
            root: "src/main.rs",
            edition: "2024",
        };
        let ws_1 = Some(blaze_ids::ContentId::of("ws test", b"workspace-1"));
        let ws_2 = Some(blaze_ids::ContentId::of("ws test", b"workspace-2"));
        let crate_1 = blaze_id::CrateItemKey(blaze_ids::ContentId::of("crate test", b"crate-1"));
        let crate_2 = blaze_id::CrateItemKey(blaze_ids::ContentId::of("crate test", b"crate-2"));

        let run_shape = blaze_ids::ContentId::of("blaze run: the start list of a program 1", app_a.root.as_bytes());
        assert_ne!(build_program_shape(&app_a, ws_1, crate_1), run_shape, "blaze build root must not overwrite blaze run root");
        assert_ne!(
            build_program_shape(&app_a, ws_1, crate_1),
            build_program_shape(&app_a, ws_2, crate_1),
            "unrelated workspaces with identical package/bin/root must not clobber each other"
        );
        assert_ne!(
            build_program_shape(&app_a, ws_1, crate_1),
            build_program_shape(&app_a, ws_1, crate_2),
            "unrelated single-crate projects with different crate identity must not collide"
        );
        assert_ne!(
            build_program_shape(&app_a, ws_1, crate_1),
            build_program_shape(&app_b, ws_1, crate_1),
            "distinct packages with src/main.rs must not collide"
        );
        assert_eq!(
            build_program_shape(&app_a, ws_1, crate_1),
            build_program_shape(&app_a, ws_1, crate_1),
            "same program across worktrees shares one root"
        );
    }

    #[test]
    fn export_keep_program_roots_non_toolchain_code_across_gc_and_control_sweeps_it() {
        use core::time::Duration;
        use blaze_cas::Key as CasKey;
        use blaze_cas::plain::{GRACE_NS, LEASE_NS, Liveness, Settings as StoreSettings};
        use blaze_core::FileName;
        use blaze_core::sim::{Faults, Sim};
        use blaze_ids::ContentId;
        use blaze_keyed::kind::{Namespace, ReservedTag};
        use blaze_ladder::code_records::{CodeClass, CodeStore};
        use crate::store::plain_place::{Facts, after_answer, config, open, test_cx};

        let run_history = |root_program: bool| -> (usize, usize, bool) {
            let alloc = blaze_own::testing::heap().alloc();
            let open_proc = |sim: Sim, nonce: u64| {
                let mut cfg = config(FileName::new("store").expect("dir"), &StoreSettings::default(), Facts { boot: Some(1), nonce }, alloc);
                cfg.liveness = Liveness::Reached;
                open(sim, cfg, alloc).expect("open store")
            };
            let code_key = |tag: &'static str, n: u32| CodeKey(ContentId::of(tag, &n.to_le_bytes()));
            let payload = |n: u32| -> std::vec::Vec<u8> {
                (0..4096).map(|i| ((n as usize).wrapping_mul(131).wrapping_add(i) & 0xff) as u8).collect()
            };
            let content_key = |bytes: &[u8]| CodeKey(ContentId::of("export gc test content", bytes));

            let picked = run_package::Program {
                package: "tieline-registryd",
                bin: "tieline-registryd",
                manifest: "crates/tieline-registryd/Cargo.toml",
                root: "crates/tieline-registryd/src/main.rs",
                edition: "2024",
            };
            let ws_id = Some(ContentId::of("export gc test ws", b"tieline"));
            let crate_key = blaze_id::CrateItemKey(ContentId::of("export gc test crate", b"tieline-registryd"));
            let ids_table = CasKey(ContentId::of("export gc test run_ids", b"table"));
            let today = crate::start_list::Today {
                certificate: crate::start_list::Certificate::for_tests([0x42; 32]),
                name: crate::start_list::ListName::of(&build_program_shape(&picked, ws_id, crate_key)),
                tables: [ids_table, ids_table],
            };

            let sim = Sim::new(77, Faults::default());
            let lent = open_proc(sim, 1);
            lent.put(&ids_table, Namespace::LOCAL, ReservedTag::Drive.tag(), b"run-ids-table-bytes").expect("put ids table");
            let mut codes = HomeCodeStore::new(&lent);
            for i in 0..8u32 {
                let bytes = payload(i);
                let ck = content_key(&bytes);
                codes.put(CodeClass::Program, ck, &bytes).expect("put prog");
                codes.point(CodeClass::Program, code_key("export prog key", i), ck).expect("point prog");
            }
            for i in 100..104u32 {
                let bytes = payload(i);
                let ck = content_key(&bytes);
                codes.put(CodeClass::Toolchain, ck, &bytes).expect("put tool");
                codes.point(CodeClass::Toolchain, code_key("export tool key", i), ck).expect("point tool");
            }
            let walked = codes.reached();
            let tool_made = codes.toolchain_made();
            drop(codes);
            if root_program {
                let kept = keep_export_roots(&lent, &today, blaze_toolchain::PINNED, &walked, &tool_made);
                kept.program.expect("program root");
                kept.toolchain.expect("toolchain root");
            } else {
                // Control (rule 23): pre-fix behavior that only called `keep_toolchain`.
                crate::store::roots::keep_toolchain(&lent, blaze_toolchain::PINNED, &tool_made, &[]).expect("toolchain root");
            }
            after_answer(&test_cx(), &lent, 0).expect("commit export");
            let mut sim = lent.into_store().into_driver();

            // Run GC compaction slices past lease + grace.
            sim.advance(Duration::from_nanos(LEASE_NS.max(GRACE_NS)) + Duration::from_secs(60));
            let gc = open_proc(sim, 2);
            let _ = gc.compact_foreground(32).expect("gc compact");
            let mut sim = gc.into_store().into_driver();
            sim.advance(Duration::from_nanos(GRACE_NS) + Duration::from_secs(60));
            let gc2 = open_proc(sim, 3);
            let _ = gc2.compact_foreground(32).expect("gc2 compact");
            let sim = gc2.into_store().into_driver();

            // Next `blaze build` probes all entries and the RunIds table.
            let verify = open_proc(sim, 4);
            let codes = HomeCodeStore::new(&verify);
            let mut prog_hits = 0usize;
            for i in 0..8u32 {
                if entry_of(&codes, code_key("export prog key", i)).expect("read prog") == Some(payload(i).as_slice()) {
                    prog_hits += 1;
                }
            }
            let mut tool_hits = 0usize;
            for i in 100..104u32 {
                if entry_of(&codes, code_key("export tool key", i)).expect("read tool") == Some(payload(i).as_slice()) {
                    tool_hits += 1;
                }
            }
            let has_ids_table = verify.get(&ids_table).expect("read ids table").is_some();
            (prog_hits, tool_hits, has_ids_table)
        };

        let (prog_hits, tool_hits, has_ids_table) = run_history(true);
        assert_eq!(prog_hits, 8, "keep_export_roots must keep all 8 non-toolchain program code entries across GC");
        assert_eq!(tool_hits, 4, "keep_export_roots must keep all 4 toolchain entries across GC");
        assert!(has_ids_table, "keep_export_roots must keep the RunIds table across GC");

        let (ctrl_prog, ctrl_tool, ctrl_ids) = run_history(false);
        assert_eq!(ctrl_prog, 0, "control without keep_program must sweep all unrooted program code entries");
        assert_eq!(ctrl_tool, 4, "control still keeps toolchain entries");
        assert!(!ctrl_ids, "control without keep_program must sweep the unrooted RunIds table");
    }

    #[test]
    fn keep_store_error_formats_class_and_cause() {
        let err = ExportCliError::KeepStore { class: "store commit", why: blaze_cas::plain::LentError::Arena { bytes: 4096 } };
        let msg = std::format!("{err}");
        assert!(msg.contains("keeping store commit in the store failed"), "{msg}");
        assert!(msg.contains("4096"), "{msg}");
        // The store's own error is carried whole, not as words: it is matched out by variant.
        let ExportCliError::KeepStore { why: blaze_cas::plain::LentError::Arena { bytes }, .. } = err else {
            panic!("KeepStore must carry the store's LentError: {msg}");
        };
        assert_eq!(bytes, 4096);
    }

    #[test]
    fn lir_only_code_store_intercepts_stubs_and_forwards_real_entries() {
        use blaze_cas::plain::Settings as StoreSettings;
        use blaze_core::FileName;
        use blaze_core::sim::{Faults, Sim};
        use blaze_ids::ContentId;
        use blaze_ladder::code_records::{CodeClass, CodeStore};
        use crate::store::plain_place::{Facts, config, open};

        let alloc = blaze_own::testing::heap().alloc();
        let sim = Sim::new(91, Faults::default());
        let cfg = config(
            FileName::new("store").expect("dir"),
            &StoreSettings::default(),
            Facts { boot: Some(1), nonce: 1 },
            alloc,
        );
        let lent = open(sim, cfg, alloc).expect("open store");
        let mut codes = HomeCodeStore::new(&lent);

        let stub_bytes = *b"BLZLRS01\x01\x02\x03\x04";
        assert!(stub_bytes.starts_with(LIR_STUB_MAGIC));
        let stub_content = CodeKey(ContentId::of("lir stub content test", &stub_bytes));
        let stub_inst = CodeKey(ContentId::of("lir stub inst test", b"inst-stub"));

        let real_bytes = b"BZCEreal-code-record-payload";
        let real_content = CodeKey(ContentId::of("real entry content test", real_bytes));
        let real_inst = CodeKey(ContentId::of("real entry inst test", b"inst-real"));

        {
            let mut wrapped = LirOnlyCodeStore::new(&mut codes, true);
            wrapped.put(CodeClass::Program, stub_content, &stub_bytes).expect("store stub under content key");
            wrapped.point(CodeClass::Program, stub_inst, stub_content).expect("point stub under domain-separated key");

            wrapped.put(CodeClass::Program, real_content, real_bytes).expect("forward real put");
            wrapped.point(CodeClass::Program, real_inst, real_content).expect("forward real point");
        }

        // Store isolation invariant (Rule 21 & Rule 51): raw HomeCodeStore (`blaze run`/`blaze test`)
        // and `EmitMode::Full` (`accept_lir_stubs = false`) NEVER observe `BLZLRS01` under `stub_inst`.
        assert_eq!(codes.pointed(stub_inst).expect("pointed stub inst"), None);
        assert_eq!(entry_of(&codes, stub_inst).expect("entry_of stub"), None);
        {
            let full_store = LirOnlyCodeStore::new(&mut codes, false);
            assert_eq!(full_store.pointed(stub_inst).expect("full mode pointed stub inst"), None);
        }

        // Incremental `EmitMode::LirOnly` cache-hit invariant: `LirOnlyCodeStore` (`accept_lir_stubs = true`)
        // resolves `stub_inst -> stub_content -> stub_bytes` in O(1) without re-lowering!
        {
            let lir_store = LirOnlyCodeStore::new(&mut codes, true);
            assert_eq!(lir_store.pointed(stub_inst).expect("lir mode pointed stub inst"), Some(stub_content));
            assert_eq!(lir_store.get(stub_content).expect("lir mode get stub content"), Some(stub_bytes.as_slice()));
            assert_eq!(lir_store.pointed(real_inst).expect("lir mode pointed real inst"), Some(real_content));
        }

        // Real CodeRecord entry passed straight through.
        assert_eq!(codes.pointed(real_inst).expect("pointed real inst"), Some(real_content));
        assert_eq!(entry_of(&codes, real_inst).expect("entry_of real"), Some(real_bytes.as_slice()));
    }

    #[test]
    fn steal_next_lpt_batch_claims_heavy_head_one_by_one_and_covers_all_indices_once() {
        use core::sync::atomic::AtomicUsize;

        let next = bstd::sync::CachePadded::new(AtomicUsize::new(0));
        let count = 40usize;
        let single_prefix = 8usize;
        let tail_batch = 4usize;

        let mut seen = [0u8; 40];
        let mut ranges: AVec<'_, (usize, usize)> = Vec::new_in(blaze_own::testing::heap().alloc());
        while let Some((s, e)) = steal_next_lpt_batch(&next, single_prefix, tail_batch, count) {
            ranges.push((s, e));
            for slot in &mut seen[s..e] {
                *slot += 1;
            }
        }
        assert!(seen.iter().all(|&c| c == 1), "every index in 0..{count} must be claimed exactly once");
        for &(s, e) in ranges.as_slice().iter().take(single_prefix) {
            assert_eq!(e - s, 1, "head LPT items 0..{single_prefix} must be stolen 1-by-1 (got {s}..{e})");
        }
        assert!(
            ranges.iter().any(|&(s, e)| e - s == tail_batch),
            "middle bulk must steal in batches of {tail_batch}"
        );
        for &(s, e) in ranges.as_slice().iter().rev().take(single_prefix) {
            assert_eq!(e - s, 1, "tail items must be stolen 1-by-1 (got {s}..{e})");
        }
    }

    #[test]
    fn parallel_assemble_helpers_match_serial_materialize_and_datum_bit_identically() {
        let frame = Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("frame");
        let erased = Erased::new(&frame);
        let bump = erased.bump();
        let alloc = bump.alloc();
        let heap = blaze_own::testing::heap();
        let shared = heap.shared();

        // 1. `materialize_positionless_shared` matches `materialize_positionless` byte-for-byte.
        let mut rec = CodeRecord::new_in(alloc);
        rec.code.extend_from_slice(&0xD65F_03C0u32.to_le_bytes());
        rec.relro.extend_from_slice(&[0u8; 8]);
        rec.positions.push(PositionRow {
            part: PositionPart::Relro,
            at: 0,
            field: PositionField::Line,
            item: 0x4567,
            site: 22,
        });
        rec.positions.push(PositionRow {
            part: PositionPart::Relro,
            at: 4,
            field: PositionField::Col,
            item: 0x4567,
            site: 22,
        });
        let mut encoded = Vec::new_in(alloc);
        rec.seal().expect("seal").encode(&mut encoded);
        let raw_view = CodeView::read(encoded.as_slice()).expect("read");
        let sym = CodeSymbol::of_name("par_assemble_pos");

        let serial_view = materialize_positionless(sym, raw_view, |_, _| Ok((99, 13)), &frame, bump, heap).expect("serial");
        let par_rec = materialize_positionless_shared(sym, raw_view, |_, _| Ok((99, 13)), alloc, shared).expect("par");
        let AssembledRecord::Materialized(par_bytes) = par_rec else {
            panic!("position-bearing record must materialize");
        };
        let par_view = CodeView::read(par_bytes.as_slice()).expect("read par");
        assert_eq!(par_view.code(), serial_view.code());
        assert_eq!(par_view.relro(), serial_view.relro());
        assert_eq!(par_view.positions(), 0);

        // Zero-position record must stay zero-copy `Borrowed`.
        let zero_rec = materialize_positionless_shared(sym, serial_view, |_, _| Ok((1, 1)), alloc, shared).expect("zero");
        assert!(matches!(zero_rec, AssembledRecord::Borrowed(_)));

        // 2. `datum_to_export_shared` matches `datum_to_export` identically.
        let mut d = Datum::new_in(DatumPlace::Writable, 3, alloc);
        d.bytes.extend_from_slice(&[7u8; 16]);
        let func_target = Target { space: Space::Func, symbol: CodeSymbol::of_name("g") };
        let idx = d.target(func_target);
        d.words.push(blaze_code::record::Word { at: 0, target: OWN_DATUM, addend: 8 });
        d.words.push(blaze_code::record::Word { at: 8, target: idx, addend: 0 });
        let mut d_bytes = Vec::new_in(alloc);
        d.seal().expect("seal datum").encode(&mut d_bytes);
        let dv = DatumView::read(d_bytes.as_slice()).expect("read datum");
        let target = Target { space: Space::Static, symbol: CodeSymbol::of_name("S_PAR") };

        let s_out = datum_to_export(target, &dv, bump, heap).expect("serial datum");
        let p_out = datum_to_export_shared(target, &dv, shared).expect("par datum");
        assert_eq!(p_out.target, s_out.target);
        assert_eq!(p_out.bytes, s_out.bytes);
        assert_eq!(p_out.align, s_out.align);
        assert_eq!(p_out.place, s_out.place);
        assert_eq!(p_out.words.as_slice(), s_out.words);
        assert_eq!(p_out.outside.as_slice(), s_out.outside);
    }

    #[test]
    fn cli_lto_scheduler_dst_interleavings_failures_and_oracle() {
        use core::sync::atomic::AtomicUsize;

        let shared = blaze_own::testing::heap().shared();
        blaze_sim::check(blaze_sim::Config::cases(100), |tape| {
            let worker_count = usize::try_from(tape.int_in(1..=8u64, "workers")).expect("workers");
            let count = usize::try_from(tape.int_in(0..=64u64, "count")).expect("count");
            let inject_worker_err = tape.coin("inject worker error");
            let inject_scope_err = tape.coin("inject scope error");
            let fail_worker = if inject_worker_err {
                Some(usize::try_from(tape.int_in(0..=u64::try_from(worker_count - 1).expect("w"), "fail worker")).expect("fw"))
            } else {
                None
            };
            let fail_after_steps = usize::try_from(tape.int_in(0..=4u64, "fail after steps")).expect("steps");

            let batch = lto_batch_size(count, worker_count.min(count.max(1)));
            let next = bstd::sync::CachePadded::new(AtomicUsize::new(0));
            let eval_item = |idx: usize| -> u64 {
                let x = u64::try_from(idx).expect("idx");
                x.wrapping_mul(0x9E37_79B9_7F4A_7C15).rotate_left(13) ^ x.wrapping_add(17)
            };

            // Sequential oracle.
            let mut oracle: Vec<u64, SharedAlloc<'static>> = Vec::with_capacity_in(count, shared);
            for idx in 0..count {
                oracle.push(eval_item(idx));
            }

            // Simulate concurrent step-by-step interleavings across `worker_count` workers sharing
            // the production atomic `steal_next_batch` cursor.
            struct SimWorker {
                pending: Option<(usize, usize)>,
                done: bool,
                steps: usize,
                failed: Option<&'static str>,
                out: Vec<(usize, u64), SharedAlloc<'static>>,
            }
            let mut workers: Vec<SimWorker, SharedAlloc<'static>> = Vec::with_capacity_in(worker_count, shared);
            for _ in 0..worker_count {
                workers.push(SimWorker {
                    pending: None,
                    done: false,
                    steps: 0,
                    failed: None,
                    out: Vec::new_in(shared),
                });
            }
            let mut hits: Vec<usize, SharedAlloc<'static>> = Vec::with_capacity_in(count, shared);
            for _ in 0..count {
                hits.push(0);
            }

            loop {
                let mut active: Vec<usize, SharedAlloc<'static>> = Vec::with_capacity_in(worker_count, shared);
                for (w_idx, w) in workers.iter().enumerate() {
                    if !w.done {
                        active.push(w_idx);
                    }
                }
                if active.is_empty() {
                    break;
                }
                let pick_pos = usize::try_from(
                    tape.int_in(0..=u64::try_from(active.len() - 1).expect("active"), "pick worker"),
                )
                .expect("pick");
                let w_idx = active[pick_pos];
                let w = &mut workers[w_idx];

                if fail_worker == Some(w_idx) && w.steps >= fail_after_steps {
                    w.failed = Some("injected worker cancellation");
                    w.done = true;
                    continue;
                }

                if let Some((cur, end)) = w.pending {
                    hits[cur] += 1;
                    w.out.push((cur, eval_item(cur)));
                    w.steps += 1;
                    if cur + 1 < end {
                        w.pending = Some((cur + 1, end));
                    } else {
                        w.pending = None;
                    }
                } else if let Some((start, end)) = steal_next_batch(&next, batch, count) {
                    w.pending = Some((start, end));
                } else {
                    w.done = true;
                }
            }

            // Shuffle worker completion order before merging through `collect_lto_worker_parts`.
            let mut order: Vec<usize, SharedAlloc<'static>> = Vec::with_capacity_in(worker_count, shared);
            for i in 0..worker_count {
                order.push(i);
            }
            for i in (1..order.len()).rev() {
                let j = usize::try_from(tape.int_in(0..=u64::try_from(i).expect("i"), "shuffle")).expect("j");
                order.swap(i, j);
            }

            let mut any_failed = inject_scope_err;
            let mut raw_parts: Vec<Option<Result<Vec<(usize, u64), SharedAlloc<'static>>, &'static str>>, SharedAlloc<'static>> =
                Vec::with_capacity_in(worker_count, shared);
            for w in workers {
                if let Some(err) = w.failed {
                    any_failed = true;
                    raw_parts.push(Some(Err(err)));
                } else {
                    raw_parts.push(Some(Ok(w.out)));
                }
            }
            let mut shuffled_parts: Vec<Result<Vec<(usize, u64), SharedAlloc<'static>>, &'static str>, SharedAlloc<'static>> =
                Vec::with_capacity_in(worker_count, shared);
            for idx in order {
                if let Some(part) = raw_parts[idx].take() {
                    shuffled_parts.push(part);
                }
            }

            let got = collect_lto_worker_parts(count, shuffled_parts, inject_scope_err, shared);
            if any_failed {
                assert!(
                    got.is_err(),
                    "expected worker/scope failure to propagate (worker_err={inject_worker_err}, scope_err={inject_scope_err})"
                );
            } else {
                let got = got.expect("clean concurrent schedule must succeed");
                assert_eq!(got.as_slice(), oracle.as_slice(), "merged output must match sequential oracle");
                for (idx, &h) in hits.iter().enumerate() {
                    assert_eq!(h, 1, "index {idx} must be executed exactly once, got {h}");
                }
            }
        });
    }

    #[test]
    fn cli_lto_scheduler_dst_catches_planted_bugs() {
        let shared = blaze_own::testing::heap().shared();
        let oracle: [u64; 4] = [10, 20, 30, 40];

        // Planted bug 1: skipping index-order restoration (concatenating shuffled worker outputs).
        let mut p0 = Vec::new_in(shared);
        p0.push((2usize, 30u64));
        p0.push((3usize, 40u64));
        let mut p1 = Vec::new_in(shared);
        p1.push((0usize, 10u64));
        p1.push((1usize, 20u64));
        let mut buggy_concat: Vec<u64, SharedAlloc<'static>> = Vec::new_in(shared);
        for &(_, v) in p0.iter().chain(p1.iter()) {
            buggy_concat.push(v);
        }
        assert_ne!(
            buggy_concat.as_slice(),
            &oracle,
            "Rule 23 control: oracle must catch unordered worker concatenation"
        );
        let mut good_parts = Vec::new_in(shared);
        good_parts.push(Ok(p0));
        good_parts.push(Ok(p1));
        assert_eq!(
            collect_lto_worker_parts(4, good_parts, false, shared).expect("valid").as_slice(),
            &oracle
        );

        // Planted bug 2: duplicate index emitted by two workers must be refused.
        let mut d0 = Vec::new_in(shared);
        d0.push((0usize, 10u64));
        d0.push((1usize, 20u64));
        let mut d1 = Vec::new_in(shared);
        d1.push((1usize, 20u64));
        d1.push((2usize, 30u64));
        d1.push((3usize, 40u64));
        let mut dup_parts = Vec::new_in(shared);
        dup_parts.push(Ok(d0));
        dup_parts.push(Ok(d1));
        assert!(
            collect_lto_worker_parts(4, dup_parts, false, shared).is_err(),
            "Rule 23 control: duplicate index must be caught"
        );

        // Planted bug 3: dropped index must be refused.
        let mut m0 = Vec::new_in(shared);
        m0.push((0usize, 10u64));
        m0.push((1usize, 20u64));
        let mut m1 = Vec::new_in(shared);
        m1.push((3usize, 40u64));
        let mut missing_parts = Vec::new_in(shared);
        missing_parts.push(Ok(m0));
        missing_parts.push(Ok(m1));
        assert!(
            collect_lto_worker_parts(4, missing_parts, false, shared).is_err(),
            "Rule 23 control: missing index must be caught"
        );

        // Planted bug 4: worker cancellation/failure must never be swallowed.
        let mut f0 = Vec::new_in(shared);
        f0.push((0usize, 10u64));
        let mut err_parts = Vec::new_in(shared);
        err_parts.push(Ok(f0));
        err_parts.push(Err("export LTO worker stopped"));
        assert!(
            collect_lto_worker_parts(4, err_parts, false, shared).is_err(),
            "Rule 23 control: worker failure must propagate"
        );
    }

    #[test]
    fn cli_lto_runner_parallel_workers_match_sequential_lto() {
        use blaze_ladder::run::make_one::export_lto::ExportLtoRunner;
        use blaze_lir::{
            BlockKind, Flags, Op, Ty, View,
            body::{Bodies, BodyId, Target},
            builder::{Builder, Full, Param, Variadic},
            func::{Conv, RefId, RefKind},
            inline::{InlinePolicy, NoWeights},
            lto::{ModuleBody, lto_optimize_module, lto_optimize_module_par},
            verify,
        };
        use bstd::io::{Io, Limits, SimWorld};
        use core::num::NonZeroU32;
        use core::sync::atomic::{AtomicUsize, Ordering};

        let shared = blaze_own::testing::heap().shared();
        let alloc = Alloc::from(shared);
        let io = Io::simulated(SimWorld::new(101, Limits::USUAL));
        let workers = NonZeroU32::new(4).expect("4 workers");

        io.with_test_workers(workers, |cx| {
            assert_eq!(cx.workers(), 4, "test pool must run with 4 real workers");
            let runner = CliLtoRunner { cx, workers };

            // 1. Direct `CliLtoRunner::par_map` across serial threshold (<4) and parallel (>=4)
            //    batches, exercising scratch bump allocations and verifying exact-once execution.
            for &count in &[0usize, 1, 3, 4, 15, 64, 137] {
                let mut hit_vec: Vec<AtomicUsize, SharedAlloc<'static>> = Vec::with_capacity_in(count, shared);
                for _ in 0..count {
                    hit_vec.push(AtomicUsize::new(0));
                }
                let hits = hit_vec.as_slice();
                let got = runner
                    .par_map(count, shared, |idx, scratch| {
                        hits[idx].fetch_add(1, Ordering::Relaxed);
                        // Exercise per-worker scratch frame reset/allocation.
                        let mut tmp: Vec<u64, Alloc<'_>> = Vec::with_capacity_in(16, scratch);
                        for k in 0..16u64 {
                            tmp.push(u64::try_from(idx).expect("idx").wrapping_mul(31).wrapping_add(k));
                        }
                        tmp.iter().copied().fold(0u64, u64::wrapping_add)
                    })
                    .expect("par_map succeeds");
                assert_eq!(got.len(), count);
                for idx in 0..count {
                    assert_eq!(hits[idx].load(Ordering::Relaxed), 1, "count={count} idx={idx}");
                    let mut want = 0u64;
                    for k in 0..16u64 {
                        want = want.wrapping_add(u64::try_from(idx).expect("idx").wrapping_mul(31).wrapping_add(k));
                    }
                    assert_eq!(got[idx], want, "count={count} idx={idx}");
                }
            }

            // 2. End-to-end `lto_optimize_module_par` running on real multi-threaded `CliLtoRunner`
            //    across an 8-body multi-level DAG (forcing parallel pre-simplify AND parallel
            //    wavefront SCC inlining with >=4 SCCs in a level) vs `lto_optimize_module`.
            let leaf_ids: [BodyId; 4] = [
                BodyId([31u8; 32]),
                BodyId([32u8; 32]),
                BodyId([33u8; 32]),
                BodyId([34u8; 32]),
            ];
            let root_ids: [BodyId; 4] = [
                BodyId([41u8; 32]),
                BodyId([42u8; 32]),
                BodyId([43u8; 32]),
                BodyId([44u8; 32]),
            ];

            let mut leaf_funcs = Vec::with_capacity_in(4, shared);
            for i in 0..4u64 {
                let mut b = Builder::<_, Full>::new_in(64, alloc);
                let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
                b.set_signature(sig);
                let entry = b.create_block(BlockKind::Normal);
                b.begin(entry);
                let x = b.param(Ty::I64);
                let c = b.iconst(Ty::I64, u128::from(i + 3));
                let y = b.binary(Op::Add, Flags::NONE, x, c);
                b.ret(&[y]);
                leaf_funcs.push(b.finish_checked().expect("leaf").view().to_func_in(shared));
            }

            let mut root_funcs = Vec::with_capacity_in(4, shared);
            let mut root_refs: [(RefId, RefId); 4] = [(RefId(0), RefId(0)); 4];
            for i in 0..4usize {
                let mut b = Builder::<_, Full>::new_in(64, alloc);
                let sig = b.sig(Conv::C, Variadic::No, &[Param::of(Ty::I64)], &[Param::of(Ty::I64)]);
                b.set_signature(sig);
                let r0 = b.reference(RefKind::Func, 0);
                let r1 = b.reference(RefKind::Func, 1);
                let entry = b.create_block(BlockKind::Normal);
                b.begin(entry);
                let x = b.param(Ty::I64);
                let a = b.call(Flags::NONE, r0, sig, &[x]);
                let bb = b.call(Flags::NONE, r1, sig, &[a]);
                b.ret(&[bb]);
                root_refs[i] = (r0, r1);
                root_funcs.push(b.finish_checked().expect("root").view().to_func_in(shared));
            }

            struct EightBodyBank<'a> {
                leaf_ids: [BodyId; 4],
                root_ids: [BodyId; 4],
                root_refs: [(RefId, RefId); 4],
                leaf_views: [View<'a>; 4],
            }

            impl Bodies for EightBodyBank<'_> {
                fn callee(&self, from: BodyId, reference: RefId) -> Option<(BodyId, View<'_>)> {
                    for i in 0..4 {
                        if from == self.root_ids[i] {
                            let (r0, r1) = self.root_refs[i];
                            if reference == r0 {
                                return Some((self.leaf_ids[i], self.leaf_views[i]));
                            }
                            if reference == r1 {
                                let next = (i + 1) % 4;
                                return Some((self.leaf_ids[next], self.leaf_views[next]));
                            }
                        }
                    }
                    None
                }

                fn target(&self, from: BodyId, reference: RefId) -> Option<Target> {
                    self.callee(from, reference).map(|(id, _)| Target::Func(id))
                }
            }

            let bank = EightBodyBank {
                leaf_ids,
                root_ids,
                root_refs,
                leaf_views: [
                    leaf_funcs[0].view(),
                    leaf_funcs[1].view(),
                    leaf_funcs[2].view(),
                    leaf_funcs[3].view(),
                ],
            };

            let mut seq_mod = Vec::with_capacity_in(8, alloc);
            let mut par_mod = Vec::with_capacity_in(8, shared);
            for i in 0..4 {
                seq_mod.push(ModuleBody { id: root_ids[i], func: root_funcs[i].view().to_func_in(alloc) });
                par_mod.push(ModuleBody { id: root_ids[i], func: root_funcs[i].view().to_func_in(shared) });
            }
            for i in 0..4 {
                seq_mod.push(ModuleBody { id: leaf_ids[i], func: leaf_funcs[i].view().to_func_in(alloc) });
                par_mod.push(ModuleBody { id: leaf_ids[i], func: leaf_funcs[i].view().to_func_in(shared) });
            }

            let policy = InlinePolicy::default();
            let seq = lto_optimize_module(seq_mod, &bank, &NoWeights, policy, alloc).expect("seq lto");
            let par = lto_optimize_module_par(par_mod, &bank, &NoWeights, policy, shared, &runner).expect("par lto");

            assert_eq!(par.scc_count, seq.scc_count);
            assert_eq!(par.total_inlined_bodies, seq.total_inlined_bodies);
            assert!(par.total_inlined_bodies >= 8, "expected all 8 root->leaf calls inlined");
            assert_eq!(par.bodies.len(), seq.bodies.len());
            for (p, s) in par.bodies.iter().zip(seq.bodies.iter()) {
                assert_eq!(p.id, s.id);
                assert_eq!(p.summary.summary_hash, s.summary.summary_hash);
                assert_eq!(p.prev_summary.summary_hash, s.prev_summary.summary_hash);
                assert_eq!(p.read.as_slice(), s.read.as_slice());
                assert_eq!(p.imported_refs.as_slice(), s.imported_refs.as_slice());
                assert_eq!(p.func.view().ops, s.func.view().ops);
                assert_eq!(p.func.view().data, s.func.view().data);
                assert_eq!(p.func.view().extra, s.func.view().extra);
                verify(p.func.view()).expect("verified post-LTO IR");
            }
        });
    }

    #[test]
    fn top_slow_and_large_bounds_eviction_and_tie_breaking() {
        let shared = blaze_own::testing::heap().shared();
        let mut top = CompileTopStats::new_in(shared);

        // Insert 25 functions with distinct compile times and LIR sizes.
        for i in 0..25u64 {
            let name = std::format!("crate_a::fn_{i:02}");
            top.record_key(FnCompileKey {
                name: name.as_str(),
                lower_ns: i * 1_000_000,
                build_ns: i * 2_000_000,
                emit_ns: i * 500_000,
                insts: (24 - i) * 100,
                blocks: (24 - i) * 5,
                frame_estimate: (24 - i) * 1024,
                entry_bytes: 512,
            });
        }
        assert_eq!(top.slowest.len(), TOP_FN_LIMIT);
        assert_eq!(top.largest.len(), TOP_FN_LIMIT);
        // Slowest: fn_24 down to fn_15.
        for (rank, entry) in top.slowest.iter().enumerate() {
            let want = 24 - u64::try_from(rank).expect("rank");
            assert_eq!(entry.name.as_str(), std::format!("crate_a::fn_{want:02}"));
            assert_eq!(entry.key().total_ns(), want * 3_500_000);
        }
        // Largest: fn_00 down to fn_09.
        for (rank, entry) in top.largest.iter().enumerate() {
            let want = u64::try_from(rank).expect("rank");
            assert_eq!(entry.name.as_str(), std::format!("crate_a::fn_{want:02}"));
            assert_eq!(entry.insts, (24 - want) * 100);
        }

        // Tie-breaking (Rule 25): 12 functions with identical total_ns and insts, inserted in
        // reverse alphabetical order; top-10 must keep the lexicographically first 10 names.
        let mut tied = CompileTopStats::new_in(shared);
        for c in (b'a'..=b'l').rev() {
            let name = std::format!("tied::fn_{}", c as char);
            tied.record_key(FnCompileKey {
                name: name.as_str(),
                lower_ns: 1_000_000,
                build_ns: 2_000_000,
                emit_ns: 3_000_000,
                insts: 500,
                blocks: 10,
                frame_estimate: 8192,
                entry_bytes: 1024,
            });
        }
        assert_eq!(tied.slowest.len(), TOP_FN_LIMIT);
        assert_eq!(tied.largest.len(), TOP_FN_LIMIT);
        for (rank, c) in (b'a'..=b'j').enumerate() {
            let want = std::format!("tied::fn_{}", c as char);
            assert_eq!(tied.slowest[rank].name.as_str(), want);
            assert_eq!(tied.largest[rank].name.as_str(), want);
        }

        // Secondary size tie-breaker: equal `insts`, higher `frame_estimate` ranks first.
        let mut frame_tie = CompileTopStats::new_in(shared);
        frame_tie.record_key(FnCompileKey {
            name: "a::small_frame",
            lower_ns: 10,
            build_ns: 10,
            emit_ns: 10,
            insts: 100,
            blocks: 4,
            frame_estimate: 2048,
            entry_bytes: 256,
        });
        frame_tie.record_key(FnCompileKey {
            name: "z::huge_frame",
            lower_ns: 10,
            build_ns: 10,
            emit_ns: 10,
            insts: 100,
            blocks: 4,
            frame_estimate: 65536,
            entry_bytes: 256,
        });
        assert_eq!(frame_tie.largest[0].name.as_str(), "z::huge_frame");
        assert_eq!(frame_tie.largest[1].name.as_str(), "a::small_frame");
    }

    #[test]
    fn top_slow_parallel_worker_merge_matches_sequential_for_all_schedules() {
        let shared = blaze_own::testing::heap().shared();
        blaze_sim::check(blaze_sim::Config::cases(80), |tape| {
            let worker_count = usize::try_from(tape.int_in(1..=8u64, "workers")).expect("workers");
            let fn_count = usize::try_from(tape.int_in(0..=64u64, "fns")).expect("fns");

            let mut seq = CompileTopStats::new_in(shared);
            let mut workers: Vec<CompileTopStats, SharedAlloc<'static>> = Vec::with_capacity_in(worker_count, shared);
            for _ in 0..worker_count {
                workers.push(CompileTopStats::new_in(shared));
            }

            for i in 0..fn_count {
                let w = usize::try_from(tape.int_in(0..=u64::try_from(worker_count - 1).expect("w"), "owner")).expect("owner");
                // Deliberately small value domains to force frequent ties across workers.
                let lower_ns = tape.int_in(0..=6u64, "lower") * 1_000_000;
                let build_ns = tape.int_in(0..=6u64, "build") * 1_000_000;
                let emit_ns = tape.int_in(0..=6u64, "emit") * 1_000_000;
                let insts = tape.int_in(1..=20u64, "insts") * 50;
                let blocks = tape.int_in(1..=10u64, "blocks");
                let frame_estimate = tape.int_in(1..=10u64, "frame") * 1024;
                let name = std::format!("mod_{}::fn_{i:02}", i % 5);
                let key = FnCompileKey {
                    name: name.as_str(),
                    lower_ns,
                    build_ns,
                    emit_ns,
                    insts,
                    blocks,
                    frame_estimate,
                    entry_bytes: 512,
                };
                seq.record_key(key);
                workers[w].record_key(key);
            }

            // Shuffle worker join order.
            let mut order: Vec<usize, SharedAlloc<'static>> = Vec::with_capacity_in(worker_count, shared);
            for w in 0..worker_count {
                order.push(w);
            }
            for i in (1..order.len()).rev() {
                let j = usize::try_from(tape.int_in(0..=u64::try_from(i).expect("i"), "shuffle")).expect("j");
                order.swap(i, j);
            }

            let mut opt_workers: Vec<Option<CompileTopStats>, SharedAlloc<'static>> = Vec::with_capacity_in(worker_count, shared);
            for w in workers {
                assert!(w.slowest.len() <= TOP_FN_LIMIT);
                assert!(w.largest.len() <= TOP_FN_LIMIT);
                opt_workers.push(Some(w));
            }
            let mut merged = CompileTopStats::new_in(shared);
            for w in order {
                if let Some(part) = opt_workers[w].take() {
                    merged.merge(part);
                }
            }

            assert_eq!(merged.slowest, seq.slowest, "merged top-10 slowest must match sequential oracle");
            assert_eq!(merged.largest, seq.largest, "merged top-10 largest must match sequential oracle");
        });
    }

    #[test]
    fn top_slow_format_phases_and_tables_renders_expected_columns() {
        let frame = Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("frame");
        let erased = Erased::new(&frame);
        let shared = blaze_own::testing::heap().shared();

        let mut phase_line = String::new_in(erased.handle());
        format_build_phases_line(
            &mut phase_line,
            ExportPhaseTimes {
                front_ns: 42_000_000,
                walk_ns: 318_000_000,
                lto_ns: 85_000_000,
                link_ns: 19_000_000,
                ..ExportPhaseTimes::default()
            },
            466_000_000,
            Some(184 * 1024 * 1024 + 205 * 1024),
        );
        assert_eq!(
            phase_line.as_str(),
            "build phases: front=42ms walk=318ms lto=85ms link=19ms total=466ms peak_rss_mb=184.2"
        );

        let mut no_rss = String::new_in(erased.handle());
        format_build_phases_line(
            &mut no_rss,
            ExportPhaseTimes {
                front_ns: 1_000_000,
                walk_ns: 2_000_000,
                lto_ns: 3_000_000,
                link_ns: 4_000_000,
                ..ExportPhaseTimes::default()
            },
            10_000_000,
            None,
        );
        assert_eq!(
            no_rss.as_str(),
            "build phases: front=1ms walk=2ms lto=3ms link=4ms total=10ms"
        );

        let mut top = CompileTopStats::new_in(shared);
        let mut empty_tables = String::new_in(erased.handle());
        format_top_fn_tables(&mut empty_tables, &top);
        assert!(empty_tables.as_str().is_empty());

        top.record_key(FnCompileKey {
            name: "my_crate::big_parser::parse_expr",
            lower_ns: 10_100_000,
            build_ns: 25_400_000,
            emit_ns: 6_800_000,
            insts: 12_450,
            blocks: 312,
            frame_estimate: 145_920, // 142.5 KB
            entry_bytes: 40_960,
        });
        let mut tables = String::new_in(erased.handle());
        format_top_fn_tables(&mut tables, &top);
        let rendered = tables.as_str();
        assert!(rendered.contains("build top-10 slowest compiled fns:"), "{rendered}");
        assert!(rendered.contains("build top-10 largest compiled fns (by LIR insts / frame_estimate):"), "{rendered}");
        assert!(rendered.contains("42.3ms (10.1/25.4/6.8)"), "{rendered}");
        assert!(rendered.contains("12450"), "{rendered}");
        assert!(rendered.contains("312"), "{rendered}");
        assert!(rendered.contains("142.5"), "{rendered}");
        assert!(rendered.contains("my_crate::big_parser::parse_expr"), "{rendered}");
    }

    #[test]
    fn export_scheduler_dst_eliminates_starvation_under_skewed_giant_workloads_and_control_catches_it() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();

        // 1. Randomized blaze-sim DST across worker counts, skewed `tabled` keys, and arbitrary
        //    completion orders: verifies exact-once execution and zero starvation whenever work is
        //    queued.
        blaze_sim::check(blaze_sim::Config::cases(80), |tape| {
            let workers = usize::try_from(tape.int_in(2..=12u64, "workers")).expect("workers");
            let total_jobs = usize::try_from(tape.int_in(1..=96u64, "jobs")).expect("jobs");
            let hot_keys = usize::try_from(tape.int_in(1..=4u64, "hot_keys")).expect("hot_keys");
            let cap = 6usize;
            let low_water = 2usize;

            let mut sched: blaze_ladder::run::closure::AffinityScheduler<'_, usize> =
                blaze_ladder::run::closure::AffinityScheduler::new_in(workers, cap, low_water, alloc);
            let mut running: Vec<Vec<usize, Alloc<'static>>, Alloc<'static>> = Vec::with_capacity_in(workers, alloc);
            for _ in 0..workers {
                running.push(Vec::new_in(alloc));
            }
            let mut completed: Vec<usize, Alloc<'static>> = Vec::with_capacity_in(total_jobs, alloc);
            completed.resize(total_jobs, 0);

            let mut next_job = 0usize;
            while next_job < total_jobs || sched.in_flight() > 0 || sched.queued() > 0 {
                // Enqueue a random burst of jobs (strongly skewed toward `hot_keys`).
                let burst = usize::try_from(tape.int_in(1..=8u64, "burst")).expect("burst");
                for _ in 0..burst {
                    if next_job >= total_jobs || sched.in_flight() >= sched.max_in_flight() {
                        break;
                    }
                    let skew = tape.coin("skewed");
                    let tabled = if skew {
                        let k = tape.int_in(0..=u64::try_from(hot_keys - 1).expect("hk"), "hot_k");
                        ItemKey(u128::from(k) + 1)
                    } else {
                        ItemKey(u128::from(u64::try_from(next_job).expect("nj")) + 10_000)
                    };
                    let job_id = next_job;
                    next_job += 1;
                    if let Some((w, id)) = sched.enqueue(tabled, job_id) {
                        running[w].push(id);
                    }
                }
                while let Some((w, id)) = sched.next_refill() {
                    running[w].push(id);
                }

                // Core zero-starvation invariant: whenever queued work exists, NO worker may sit
                // below `low_water`.
                if sched.queued() > 0 {
                    for w in 0..workers {
                        assert!(
                            running[w].len() >= low_water,
                            "starved worker {w} has {} < {low_water} while {} jobs queued",
                            running[w].len(),
                            sched.queued()
                        );
                    }
                }

                // Complete one job from a randomly chosen non-empty worker.
                let mut busy: Vec<usize, Alloc<'static>> = Vec::with_capacity_in(workers, alloc);
                for w in 0..workers {
                    if !running[w].is_empty() {
                        busy.push(w);
                    }
                }
                if busy.is_empty() {
                    break;
                }
                let pick = usize::try_from(tape.int_in(0..=u64::try_from(busy.len() - 1).expect("b"), "done_w")).expect("pick");
                let w = busy[pick];
                let finished = running[w].remove_shift(0);
                completed[finished] += 1;
                sched.on_complete(w);
                while let Some(id) = sched.next_dispatch_for(w) {
                    running[w].push(id);
                }
                while let Some((rw, id)) = sched.next_refill() {
                    running[rw].push(id);
                }
            }

            assert_eq!(sched.in_flight(), 0);
            assert_eq!(sched.queued(), 0);
            for (job_id, &hits) in completed.iter().enumerate() {
                assert_eq!(hits, 1, "job {job_id} must complete exactly once, got {hits}");
            }
        });

        // 2. Deterministic giant-function scenario + Rule 23 planted-bug control:
        //    8 workers, 64 jobs all hashing to the same `home` worker where job 0 is a giant
        //    function taking 40 ticks and jobs 1..64 take 1 tick each.
        let run_giant_scenario = |steal: bool| -> (usize, usize) {
            let workers = 8usize;
            let total = 64usize;
            let mut sched: blaze_ladder::run::closure::AffinityScheduler<'_, (usize, usize)> =
                blaze_ladder::run::closure::AffinityScheduler::new_in(workers, 4, 2, alloc);
            if !steal {
                sched.disable_stealing_for_test();
            }
            let giant_key = ItemKey(0xDEAD_BEEF_CAFE_BABEu128);
            let mut in_prog: Vec<blaze_own::VecDeque<(usize, usize), Alloc<'static>>, Alloc<'static>> = Vec::with_capacity_in(workers, alloc);
            for _ in 0..workers {
                in_prog.push(blaze_own::VecDeque::new_in(alloc));
            }
            for id in 0..total {
                let dur = if id == 0 { 40usize } else { 1usize };
                if let Some((w, job)) = sched.enqueue(giant_key, (id, dur)) {
                    in_prog[w].push_back(job);
                }
            }
            while let Some((w, job)) = sched.next_refill() {
                in_prog[w].push_back(job);
            }
            let mut ticks = 0usize;
            let mut idle_worker_ticks_while_queued = 0usize;
            let mut done = 0usize;
            while done < total {
                ticks += 1;
                if sched.queued() > 0 {
                    for w in 0..workers {
                        if in_prog[w].is_empty() {
                            idle_worker_ticks_while_queued += 1;
                        }
                    }
                }
                for w in 0..workers {
                    if let Some(front) = in_prog[w].front_mut() {
                        front.1 -= 1;
                        if front.1 == 0 {
                            let _ = in_prog[w].pop_front();
                            done += 1;
                            sched.on_complete(w);
                            while let Some(job) = sched.next_dispatch_for(w) {
                                in_prog[w].push_back(job);
                            }
                        }
                    }
                }
                while let Some((w, job)) = sched.next_refill() {
                    in_prog[w].push_back(job);
                }
                assert!(ticks < 500, "bounded simulation progress");
            }
            (ticks, idle_worker_ticks_while_queued)
        };

        let (steal_ticks, steal_idle) = run_giant_scenario(true);
        assert_eq!(steal_idle, 0, "work-stealing scheduler must have 0 idle worker ticks while jobs are queued");
        // At most `per_worker_cap - 1` (= 3) pre-buffered small jobs can sit in the home worker's
        // inbox behind the 40-tick giant job; all remaining 60 small jobs are stolen by the 7
        // peers and finish in parallel well before tick 40 (independent of total job count).
        assert_eq!(steal_ticks, 43, "expected exact makespan 40 + (per_worker_cap - 1) = 43 ticks under 40-tick giant job, got {steal_ticks}");

        let (ctrl_ticks, ctrl_idle) = run_giant_scenario(false);
        assert!(ctrl_idle > 200, "Rule 23 control: disabling stealing must expose severe idle worker starvation ({ctrl_idle})");
        assert!(ctrl_ticks > 100, "Rule 23 control: disabling stealing serializes all 64 jobs behind the giant job ({ctrl_ticks})");
    }

    #[test]
    fn pre_export_checkpoint_survives_linker_failure_and_gc_and_control_loses_it() {
        use core::time::Duration;
        use blaze_cas::Key as CasKey;
        use blaze_cas::plain::{GRACE_NS, LEASE_NS, Liveness, Settings as StoreSettings};
        use blaze_core::FileName;
        use blaze_core::sim::{Faults, Sim};
        use blaze_ids::ContentId;
        use blaze_keyed::kind::{Namespace, ReservedTag};
        use blaze_ladder::code_records::{CodeClass, CodeStore};
        use crate::store::plain_place::{Facts, config, open};

        let run_with_linker_failure = |checkpoint_before_export: bool| -> (usize, usize, usize) {
            let heap = blaze_own::testing::heap();
            let alloc = heap.alloc();
            let open_proc = |sim: Sim, nonce: u64| {
                let mut cfg = config(FileName::new("store").expect("dir"), &StoreSettings::default(), Facts { boot: Some(1), nonce }, alloc);
                cfg.liveness = Liveness::Reached;
                open(sim, cfg, alloc).expect("open store")
            };
            let code_key = |tag: &'static str, n: u32| CodeKey(ContentId::of(tag, &n.to_le_bytes()));
            let payload = |n: u32| -> std::vec::Vec<u8> {
                (0..1024).map(|i| ((n as usize).wrapping_mul(97).wrapping_add(i) & 0xff) as u8).collect()
            };
            let content_key = |bytes: &[u8]| CodeKey(ContentId::of("pre-export checkpoint content", bytes));

            let picked = run_package::Program {
                package: "blaze-cli",
                bin: "blaze",
                manifest: "crates/blaze-cli/Cargo.toml",
                root: "crates/blaze-cli/src/main.rs",
                edition: "2024",
            };
            let ws_id = Some(ContentId::of("pre-export ws", b"blaze"));
            let crate_key = blaze_id::CrateItemKey(ContentId::of("pre-export crate", b"blaze-cli"));
            let ids_table = CasKey(ContentId::of("pre-export run_ids", b"table"));
            let today = crate::start_list::Today {
                certificate: crate::start_list::Certificate::for_tests([0x77; 32]),
                name: crate::start_list::ListName::of(&build_program_shape(&picked, ws_id, crate_key)),
                tables: [ids_table, ids_table],
            };

            let sim = Sim::new(91, Faults::default());
            let lent = open_proc(sim, 1);
            lent.put(&ids_table, Namespace::LOCAL, ReservedTag::Drive.tag(), b"run-ids-table").expect("put ids table");

            let mut codes = HomeCodeStore::new(&lent);
            for i in 0..6u32 {
                let bytes = payload(i);
                let ck = content_key(&bytes);
                codes.put(CodeClass::Program, ck, &bytes).expect("put prog");
                codes.point(CodeClass::Program, code_key("pre-export prog", i), ck).expect("point prog");
            }
            for i in 100..104u32 {
                let bytes = payload(i);
                let ck = content_key(&bytes);
                codes.put(CodeClass::Toolchain, ck, &bytes).expect("put tool");
                codes.point(CodeClass::Toolchain, code_key("pre-export tool", i), ck).expect("point tool");
            }
            let mut dep_typed_keys: std::vec::Vec<CasKey> = std::vec::Vec::new();
            for i in 200..204u32 {
                let key = blaze_drive::Key(ContentId::of("pre-export dep typed", &i.to_le_bytes()));
                let bytes = payload(i);
                let wrote = crate::engine_body_record::put_dep_typed_if_absent(
                    &lent,
                    key,
                    blaze_ladder::code_records::CodeClass::Program,
                    &bytes,
                )
                .expect("put dep typed");
                assert!(wrote);
                dep_typed_keys.push(CasKey(key.0));
            }

            if checkpoint_before_export {
                // Phase 3: checkpoint roots & commit BEFORE `blaze_export::export()` runs.
                codes.ensure_persisted().expect("ensure persisted");
                let mut walked = codes.reached();
                walked.extend_from_slice(&dep_typed_keys);
                let tool_made = codes.toolchain_made();
                let kept = keep_export_roots(&lent, &today, blaze_toolchain::PINNED, &walked, &tool_made);
                kept.program.expect("program root");
                kept.toolchain.expect("toolchain root");
                if lent.needs_commit() {
                    lent.commit().expect("pre-export commit");
                }
            }
            // Simulate `blaze_export::export()` failing with a linker error: `export_program`
            // returns `Err(...)`, so `engine_check`'s closing `after_answer_printed_with` NEVER
            // runs — `codes` and `lent` are simply dropped on error unwind!
            drop(codes);
            let mut sim = lent.into_store().into_driver();

            // Advance past lease + grace and run two GC compaction rounds.
            sim.advance(Duration::from_nanos(LEASE_NS.max(GRACE_NS)) + Duration::from_secs(60));
            let gc1 = open_proc(sim, 2);
            let _ = gc1.compact_foreground(32).expect("gc1");
            let mut sim = gc1.into_store().into_driver();
            sim.advance(Duration::from_nanos(GRACE_NS) + Duration::from_secs(60));
            let gc2 = open_proc(sim, 3);
            let _ = gc2.compact_foreground(32).expect("gc2");
            let sim = gc2.into_store().into_driver();

            // Reopen in the next `blaze build` and probe all compiled CodeRecords and Typed entries.
            let verify = open_proc(sim, 4);
            let codes = HomeCodeStore::new(&verify);
            let mut prog_hits = 0usize;
            for i in 0..6u32 {
                if entry_of(&codes, code_key("pre-export prog", i)).expect("read prog") == Some(payload(i).as_slice()) {
                    prog_hits += 1;
                }
            }
            let mut tool_hits = 0usize;
            for i in 100..104u32 {
                if entry_of(&codes, code_key("pre-export tool", i)).expect("read tool") == Some(payload(i).as_slice()) {
                    tool_hits += 1;
                }
            }
            let mut typed_hits = 0usize;
            for (idx, cas_key) in dep_typed_keys.iter().enumerate() {
                if verify.get(cas_key).expect("read typed").is_some_and(|l| l.bytes == payload(200 + idx as u32).as_slice()) {
                    typed_hits += 1;
                }
            }
            (prog_hits, tool_hits, typed_hits)
        };

        let (prog, tool, typed) = run_with_linker_failure(true);
        assert_eq!(prog, 6, "pre-export checkpoint must preserve all 6 program CodeRecords across linker failure + GC");
        assert_eq!(tool, 4, "pre-export checkpoint must preserve all 4 toolchain CodeRecords across linker failure + GC");
        assert_eq!(typed, 4, "pre-export checkpoint must preserve all 4 persisted dep Typed records across linker failure + GC");

        let (ctrl_prog, ctrl_tool, ctrl_typed) = run_with_linker_failure(false);
        assert_eq!(ctrl_prog, 0, "Rule 23 control: skipping pre-export checkpoint discards uncommitted program CodeRecords on linker failure");
        assert_eq!(ctrl_tool, 0, "Rule 23 control: skipping pre-export checkpoint discards uncommitted toolchain CodeRecords on linker failure");
        assert_eq!(ctrl_typed, 0, "Rule 23 control: skipping pre-export checkpoint discards uncommitted dep Typed records on linker failure");
    }

    #[test]
    fn format_lto_and_link_phases_lines_render_expected_fields() {
        let frame = Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("frame");
        let erased = Erased::new(&frame);
        let mut lto_line = String::new_in(erased.handle());
        format_lto_phases_line(
            &mut lto_line,
            ExportLtoTimes {
                bfs_ns: 12_000_000,
                pgo_ns: 3_000_000,
                inline_ns: 45_000_000,
                prep_ns: 7_000_000,
                emit_ns: 19_000_000,
                lir_hits: 999,
                lir_misses: 1,
                emit_hits: 998,
                emit_misses: 2,
            },
        );
        assert_eq!(
            lto_line.as_str(),
            "lto phases: bfs=12ms pgo=3ms inline=45ms prep=7ms emit=19ms (lir_hit=999/1000 emit_hit=998/1000)"
        );

        let mut link_line = String::new_in(erased.handle());
        format_link_phases_line(
            &mut link_line,
            11_000_000,
            ExportLinkTimes {
                eh_room_ns: 1_000_000,
                order_ns: 2_000_000,
                fold_ns: 3_000_000,
                reloc_ns: 4_000_000,
                fixups_ns: 5_000_000,
                eh_sections_ns: 6_000_000,
                write_ns: 7_000_000,
                uuid_ns: 8_000_000,
                sign_ns: 9_000_000,
            },
            10_000_000,
        );
        assert_eq!(
            link_line.as_str(),
            "link phases: assemble=11ms eh_room=1ms order=2ms fold=3ms reloc=4ms fixups=5ms eh=6ms write=7ms uuid=8ms sign=9ms io=10ms"
        );
    }

    #[test]
    fn cli_export_runner_parallel_matches_sequential_macho_and_elf() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let shared = heap.shared();

        // Build 64 synthetic ARM64 functions with calls + outside import to exercise parallel
        // folding, relocs, __text write, and Mach-O page signing through `CliExportRunner`.
        let stp: u32 = 0xA9BF_7BFD;
        let mov_fp: u32 = 0x9100_03FD;
        let ldp: u32 = 0xA8C1_7BFD;
        let ret: u32 = 0xD65F_03C0;
        let adrp_x16: u32 = 0x9000_0010;
        let ldr_x16: u32 = 0xF940_0210;
        let blr_x16: u32 = 0xD63F_0200;
        let nop: u32 = 0xD503_201F;

        let num_fns = 64usize;
        let syms: std::vec::Vec<CodeSymbol> = (0..num_fns)
            .map(|i| {
                if i == 0 {
                    CodeSymbol::of_name("main")
                } else {
                    CodeSymbol::of_name(&std::format!("cli_par_fn_{i}"))
                }
            })
            .collect();
        let mut encoded: std::vec::Vec<AVec<'static, u8>> = std::vec::Vec::with_capacity(num_fns);
        for i in 0..num_fns {
            let mut r = CodeRecord::new_in(alloc);
            r.code.extend_from_slice(&stp.to_le_bytes());
            r.code.extend_from_slice(&mov_fp.to_le_bytes());
            let call_at = u32::try_from(r.code.len()).unwrap();
            let t = r.target(Target { space: Space::Func, symbol: syms[(i + 1) % num_fns] });
            r.code.extend_from_slice(&adrp_x16.to_le_bytes());
            r.code.extend_from_slice(&ldr_x16.to_le_bytes());
            r.code.extend_from_slice(&blr_x16.to_le_bytes());
            r.sites.push(Site { at: call_at, kind: SiteKind::Call, target: t, addend: 0 });
            if i == 0 {
                let exit_at = u32::try_from(r.code.len()).unwrap();
                let te = r.outside("exit");
                r.code.extend_from_slice(&adrp_x16.to_le_bytes());
                r.code.extend_from_slice(&ldr_x16.to_le_bytes());
                r.code.extend_from_slice(&blr_x16.to_le_bytes());
                r.sites.push(Site { at: exit_at, kind: SiteKind::Call, target: te, addend: 0 });
            }
            for _ in 0..1024 {
                r.code.extend_from_slice(&nop.to_le_bytes());
            }
            r.code.extend_from_slice(&ldp.to_le_bytes());
            r.code.extend_from_slice(&ret.to_le_bytes());
            let mut buf = Vec::new_in(alloc);
            r.seal().expect("seal").encode(&mut buf);
            encoded.push(buf);
        }
        let funcs: std::vec::Vec<Function<'_>> = syms
            .iter()
            .zip(encoded.iter())
            .map(|(&symbol, bytes)| Function {
                symbol,
                record: CodeView::read(bytes.as_slice()).expect("view"),
                tier: Tier::Fast,
            })
            .collect();
        let prog = ProgramIn {
            name: "cli_export_runner_test",
            functions: &funcs,
            data: &[],
            entry: Entry::CMain { main: syms[0] },
            panic: Panic::Abort,
            personality: None,
            tls: None,
            profile: None,
            natives: None,
            exports: &[],
            inits: &[],
            bootstrap_init: None,
            symbol_names: &[],
            producer: Some(concat!("blaze ", env!("CARGO_PKG_VERSION"))),
        };

        use bstd::io::{Io, Limits, SimWorld};
        let io = Io::simulated(SimWorld::new(202, Limits::USUAL));
        let workers_4 = core::num::NonZeroU32::new(4).expect("4 workers");
        let phases = Phases::new(io.clock().expect("sim clock"));
        let began = phases.now();
        io.with_test_workers(workers_4, |cx| {
            assert_eq!(cx.workers(), 4);
            let runner_1 = CliExportRunner {
                cx,
                workers: core::num::NonZeroU32::new(1).expect("1 worker"),
                shared,
                phases: &phases,
                began,
                progress: None,
            };
            let runner_4 = CliExportRunner {
                cx,
                workers: workers_4,
                shared,
                phases: &phases,
                began,
                progress: None,
            };
            for platform in [Platform::MacosArm64, Platform::LinuxArm64] {
                let mut out_1 = Vec::new_in(alloc);
                let mut out_4 = Vec::new_in(alloc);
                let (exp_1, _) = blaze_export::export_par(&prog, platform, &mut out_1, alloc, &runner_1)
                    .expect("1-worker export_par");
                let (exp_4, _) = blaze_export::export_par(&prog, platform, &mut out_4, alloc, &runner_4)
                    .expect("4-worker export_par");
                assert_eq!(exp_1, exp_4);
                assert_eq!(out_1.as_slice(), out_4.as_slice(), "CliExportRunner must be byte-identical across worker counts");
            }
        });
    }

    #[test]
    fn in_mem_lir_slab_bounds_memory_serves_hits_and_spills_overflow() {
        let heap = blaze_own::testing::heap();
        let shared = heap.shared();
        let mut slab = InMemLirSlab::new_in(16, shared);
        let k1 = [1u8; 32];
        let k2 = [2u8; 32];
        let k3 = [3u8; 32];

        let mut p1 = Vec::new_in(shared);
        p1.extend_from_slice(&[10u8; 10]);
        assert!(slab.insert(k1, false, p1).is_none());
        assert_eq!(slab.get(&k1), Some(&[10u8; 10][..]));

        // Duplicate insert of an already-retained key must not double-count or spill.
        let mut p1_dup = Vec::new_in(shared);
        p1_dup.extend_from_slice(&[10u8; 10]);
        assert!(slab.insert(k1, false, p1_dup).is_none());

        // Second key fits exactly at the 16-byte cap.
        let mut p2 = Vec::new_in(shared);
        p2.extend_from_slice(&[20u8; 6]);
        assert!(slab.insert(k2, true, p2).is_none());
        assert_eq!(slab.get(&k2), Some(&[20u8; 6][..]));

        // Third key exceeds the 16-byte cap and must be returned for caller spill-to-CAS.
        let mut p3 = Vec::new_in(shared);
        p3.extend_from_slice(&[30u8; 4]);
        let spilled = slab.insert(k3, false, p3).expect("overflow entry must spill");
        assert_eq!(spilled.as_slice(), &[30u8; 4]);
        assert!(slab.get(&k3).is_none());
    }

    #[test]
    fn walk_edge_cache_persists_separates_exact_cert_vs_closed_and_refuses_corrupt() {
        use blaze_cas::plain::{Liveness, Namespace, Settings as StoreSettings};
        use blaze_core::FileName;
        use blaze_core::sim::{Faults, Sim};
        use crate::store::plain_place::{Facts, config, open};

        let heap = blaze_own::testing::heap();
        let frame = Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("frame");
        let erased = Erased::new(&frame);
        let alloc = erased.handle();

        let sim = Sim::new(7, Faults::default());
        let mut cfg = config(
            FileName::new("store").expect("dir"),
            &StoreSettings::default(),
            Facts { boot: Some(1), nonce: 1 },
            heap.alloc(),
        );
        cfg.liveness = Liveness::Reached;
        let lent = open(sim, cfg, heap.alloc()).expect("open store");

        let shape = blaze_ids::ContentId::of("walk edge test shape", b"bin");
        let cert_a = [0x11u8; 32];
        let cert_b = [0x22u8; 32];
        let closed_a = [0x33u8; 32];
        let closed_b = [0x44u8; 32];
        let producer = [0x55u8; 32];
        let verified = crate::test_cache::VerifiedCache::new(heap.alloc());
        let mut roots: AVec<'_, blaze_cas::Key> = Vec::new_in(alloc);

        // Cold load: empty cache.
        let mut rec = WalkEdgeRecorder::load_in(
            &lent,
            shape,
            cert_a,
            closed_a,
            producer,
            &verified,
            &mut roots,
            &frame,
            alloc,
            heap,
        )
        .expect("cold load");
        assert!(rec.prev.is_empty());
        assert!(!rec.prev_closed_only);

        let sym_closed = CodeSymbol([0xAAu8; 32]);
        let digest_closed = [0xA1u8; 32];
        let sym_ws = CodeSymbol([0xBBu8; 32]);
        let digest_ws = [0xB1u8; 32];
        let callee_closed: &[(ItemKey, &[u8])] = &[(ItemKey(10), b"std::io")];
        let callee_ws: &[(ItemKey, &[u8])] = &[(ItemKey(20), b"app::main")];

        rec.next_full
            .insert(sym_closed, digest_closed, callee_closed, &[], &[], &[], alloc)
            .expect("insert full closed");
        rec.next_full
            .insert(sym_ws, digest_ws, callee_ws, &[], &[], &[], alloc)
            .expect("insert full ws");
        rec.next_closed
            .insert(sym_closed, digest_closed, callee_closed, &[], &[], &[], alloc)
            .expect("insert closed only");

        rec.save_into(&lent, shape, cert_a, closed_a, producer, &mut roots, &frame, heap)
            .expect("save BLZCEG01");

        // 0-edit warm rebuild (`cert_a`, `closed_a`): hits exact-cert full cache (both rows!).
        let warm_exact = WalkEdgeRecorder::load_in(
            &lent,
            shape,
            cert_a,
            closed_a,
            producer,
            &verified,
            &mut roots,
            &frame,
            alloc,
            heap,
        )
        .expect("exact cert load");
        assert!(!warm_exact.prev_closed_only);
        assert!(warm_exact.prev.get(sym_closed, digest_closed).is_some());
        assert!(warm_exact.prev.get(sym_ws, digest_ws).is_some());

        // 1-line workspace edit (`cert_b`, `closed_a`): hits settled closed cache ONLY!
        let warm_edit = WalkEdgeRecorder::load_in(
            &lent,
            shape,
            cert_b,
            closed_a,
            producer,
            &verified,
            &mut roots,
            &frame,
            alloc,
            heap,
        )
        .expect("closed crates load");
        assert!(warm_edit.prev_closed_only);
        assert!(warm_edit.prev.get(sym_closed, digest_closed).is_some());
        assert!(warm_edit.prev.get(sym_ws, digest_ws).is_none());

        // Dependency/toolchain change (`cert_b`, `closed_b`): misses cleanly.
        let cold_dep = WalkEdgeRecorder::load_in(
            &lent,
            shape,
            cert_b,
            closed_b,
            producer,
            &verified,
            &mut roots,
            &frame,
            alloc,
            heap,
        )
        .expect("dep change miss");
        assert!(cold_dep.prev.is_empty());

        // Corrupt `BLZCEG01` payload under pointer must be refused cleanly (Rule 3).
        let corrupt_ptr = walk_edge_cache_ptr_key(shape, [0x99u8; 32], producer, false);
        let corrupt_bytes = b"NOT_BLZCEG01";
        let corrupt_rec = walk_edge_cache_rec_key(corrupt_bytes);
        let tag = blaze_keyed::kind::ReservedTag::Drive.tag();
        lent.put(&corrupt_rec, Namespace::LOCAL, tag, corrupt_bytes).expect("put corrupt");
        lent.point(tag, &corrupt_ptr, &corrupt_rec).expect("point corrupt");
        assert!(
            WalkEdgeRecorder::load_in(
                &lent,
                shape,
                [0x99u8; 32],
                closed_b,
                producer,
                &verified,
                &mut roots,
                &frame,
                alloc,
                heap,
            )
            .is_err(),
            "corrupt BLZCEG01 record must be refused"
        );
    }

    #[test]
    fn lpt_assemble_dispatch_order_places_largest_first_with_deterministic_symbol_tiebreak() {
        let frame = Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("frame");
        let erased = Erased::new(&frame);
        let alloc = erased.handle();

        let small = [1u8; 8];
        let med_a = [2u8; 32];
        let med_b = [3u8; 32];
        let huge = [4u8; 256];

        let sym_hi = CodeSymbol([0xFFu8; 32]);
        let sym_lo = CodeSymbol([0x01u8; 32]);
        let sym_mid = CodeSymbol([0x55u8; 32]);

        let inputs = [
            AssembleRowInput {
                symbol: sym_hi,
                tabled: ItemKey(1),
                kind: RowKind::Instance,
                payload: AssemblePayload::Entry { entry_bytes: &small },
            },
            AssembleRowInput {
                symbol: sym_hi,
                tabled: ItemKey(2),
                kind: RowKind::Instance,
                payload: AssemblePayload::LtoCached { raw_lto_bytes: &med_a },
            },
            AssembleRowInput {
                symbol: sym_lo,
                tabled: ItemKey(3),
                kind: RowKind::Instance,
                payload: AssemblePayload::LtoCached { raw_lto_bytes: &med_b },
            },
            AssembleRowInput {
                symbol: sym_mid,
                tabled: ItemKey(4),
                kind: RowKind::Instance,
                payload: AssemblePayload::UnbuiltStub { stub_bytes: &huge },
            },
        ];

        let order = lpt_assemble_dispatch_order(&inputs, alloc);
        // Row 3 (256B) first, then tie between row 2 (32B, sym_lo) before row 1 (32B, sym_hi),
        // then row 0 (8B) last.
        assert_eq!(order.as_slice(), &[3, 2, 1, 0]);
    }

    #[test]
    fn read_existing_output_file_treats_only_not_found_as_absent_and_surfaces_io_errors() {
        use bstd::io::{Io, Limits, SimWorld};

        let heap = blaze_own::testing::heap();
        let io = Io::simulated(SimWorld::new(303, Limits::USUAL));
        let fs = io.fs().expect("sim fs");
        let workers_1 = core::num::NonZeroU32::new(1).expect("1 worker");
        io.with_test_workers(workers_1, |cx| {
            let frame = Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("frame");
            // Cold path: missing file returns Ok(None).
            let missing = read_existing_output_file(cx, &fs, "out/app.blaze-slots", &frame, "missing", heap)
                .expect("NotFound must map to Ok(None)");
            assert!(missing.is_none());

            // Existing regular file returns Ok(Some(bytes)).
            let file_path = Path::new("out/app").expect("path");
            fs.root()
                .publish(cx, &file_path, Content::bytes(b"macho-bytes"), Durable::No)
                .expect("publish file");
            let present = read_existing_output_file(cx, &fs, "out/app", &frame, "present", heap)
                .expect("present file")
                .expect("Some(bytes)");
            assert_eq!(present.as_slice(), b"macho-bytes");

            // Rule 3: reading a directory path (IsADirectory) or invalid path MUST return Err, not Ok(None).
            let dir_err = read_existing_output_file(cx, &fs, "out", &frame, "dir", heap);
            assert!(dir_err.is_err(), "IsADirectory must be refused as Err, never silently swallowed");
            let bad_path = read_existing_output_file(cx, &fs, "", &frame, "bad", heap);
            assert!(bad_path.is_err(), "invalid output path must be refused as Err");
        });
    }

    #[test]
    fn make_unbuilt_stub_record_resets_row_scratch_and_returns_decodable_shared_record() {
        let heap = blaze_own::testing::heap();
        let mut row_scratch = Frame::with_reserve(1 << 20, bstd::mem::Tag::Other).expect("row scratch");
        let sym = CodeSymbol::of_name("unbuilt_cold_callee");
        let mut first_used = 0usize;
        for i in 0..32usize {
            let bytes = make_unbuilt_stub_record(
                sym,
                format_args!("blaze build: called unbuilt function #{i}"),
                &mut row_scratch,
                heap,
            )
            .expect("stub record");
            let view = CodeView::read(bytes.as_slice()).expect("decode stub CodeView");
            assert_eq!(view.positions(), 0);
            assert_eq!(view.code().len(), 14 * 4);
            if i == 0 {
                first_used = row_scratch.used();
            } else {
                // `row_scratch` is reset before each stub so repeated calls never grow linearly.
                assert!(row_scratch.used() <= first_used.saturating_add(64));
            }
        }
    }

    #[test]
    fn export_put_flusher_commits_at_batch_threshold_and_flushes_remainder() {
        use blaze_cas::Key as CasKey;
        use blaze_cas::plain::{Liveness, Namespace, Settings as StoreSettings};
        use blaze_core::FileName;
        use blaze_core::sim::{Faults, Sim};
        use blaze_ids::ContentId;
        use blaze_keyed::kind::ReservedTag;
        use crate::store::plain_place::{Facts, config, open};

        assert_eq!(EXPORT_PUT_FLUSH_BATCH, 4096);

        let heap = blaze_own::testing::heap();
        let alloc = heap.alloc();
        let open_proc = |sim: Sim, nonce: u64| {
            let mut cfg = config(
                FileName::new("store").expect("dir"),
                &StoreSettings::default(),
                Facts { boot: Some(1), nonce },
                alloc,
            );
            cfg.liveness = Liveness::Reached;
            open(sim, cfg, alloc).expect("open store")
        };

        let sim = Sim::new(404, Faults::default());
        let lent = open_proc(sim, 1);
        let mut flusher = ExportPutFlusher::new(EXPORT_PUT_FLUSH_BATCH);

        let k1 = CasKey(ContentId::of("export put flusher test", b"rec-1"));
        let k2 = CasKey(ContentId::of("export put flusher test", b"rec-2"));
        let k3 = CasKey(ContentId::of("export put flusher test", b"rec-3"));
        let tag = ReservedTag::Code.tag();

        // Accumulating up to `EXPORT_PUT_FLUSH_BATCH - 1` must NOT trigger a commit yet.
        lent.put(&k1, Namespace::LOCAL, tag, b"code-record-1").expect("put k1");
        assert!(!flusher.record_and_maybe_flush(EXPORT_PUT_FLUSH_BATCH - 1, &lent).expect("below threshold"));
        assert_eq!(flusher.unflushed_puts, EXPORT_PUT_FLUSH_BATCH - 1);
        assert!(lent.needs_commit());
        assert_eq!(lent.counts().commits, 0);

        // Reaching `EXPORT_PUT_FLUSH_BATCH` triggers `lent.commit()` and resets `unflushed_puts`.
        lent.put(&k2, Namespace::LOCAL, tag, b"code-record-2").expect("put k2");
        assert!(flusher.record_and_maybe_flush(1, &lent).expect("at threshold"));
        assert_eq!(flusher.unflushed_puts, 0);
        assert!(!lent.needs_commit());
        assert_eq!(lent.counts().commits, 1);

        // Partial remainder below threshold is committed on explicit walk-exit flush.
        lent.put(&k3, Namespace::LOCAL, tag, b"code-record-3").expect("put k3");
        assert!(!flusher.record_and_maybe_flush(1, &lent).expect("remainder below threshold"));
        assert_eq!(flusher.unflushed_puts, 1);
        assert!(lent.needs_commit());
        assert!(flusher.flush(&lent).expect("closing flush"));
        assert_eq!(flusher.unflushed_puts, 0);
        assert!(!lent.needs_commit());
        assert_eq!(lent.counts().commits, 2);

        // Repeated flush with `unflushed_puts == 0` is a no-op (zero extra commits).
        assert!(!flusher.flush(&lent).expect("noop flush"));
        assert_eq!(lent.counts().commits, 2);

        // Reopen store without calling closing `after_answer` (simulating mid-build exit/cancel):
        // all periodically and exit-flushed records are durable in CAS.
        let sim = lent.into_store().into_driver();
        let verify = open_proc(sim, 2);
        assert_eq!(verify.get(&k1).expect("get k1").map(|l| l.bytes), Some(&b"code-record-1"[..]));
        assert_eq!(verify.get(&k2).expect("get k2").map(|l| l.bytes), Some(&b"code-record-2"[..]));
        assert_eq!(verify.get(&k3).expect("get k3").map(|l| l.bytes), Some(&b"code-record-3"[..]));
    }
}
