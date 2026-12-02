//! Walk caching, root checkpointing, LIR-only stub storage, `BLZCEG01` call-graph edge cache,
//! unified `BZIR01` fast-path state, and bounded periodic CAS flushing for `blaze build`.

use blaze_code::record::Symbol as CodeSymbol;
use blaze_hash::{FixedState, Map, MapOpts, Set, SetOpts};
use blaze_ladder::body_ids::{
    self, BodyIds as _, LIR_STUB_MAGIC, LirStubView, RowKind, Scratch, Stepped, Walk, WalkEdgeCache,
};
use blaze_ladder::code_records::{CodeKey, entry_of};
use blaze_ladder::front2::program::lazy::SharedLazyFrontHandle;
use blaze_ladder::front2::source::NamesSource as _;
use blaze_ladder::run::RunError;
use blaze_ladder::run::closure::SharedTyping;
use blaze_ladder::run::make_one::export_lto::{ExportLtoMachine, built_lir_cache_key};
use blaze_ladder::run::make_one::{EmitMode, Maker};
use blaze_own::{AVec, Alloc, Erased, SharedAlloc, Vec};
use blaze_typeck::ItemKey;
use bstd::mem::Frame;

use crate::code_store::HomeCodeStore;
use crate::{CliError, run_package};

use super::error::{ExportCliError, Ignore, box_err, owned_fmt, owned_str};

/// Optional snapshot probe for fast-path BZIR01 / extended-head reuse: records any refusal via
/// [`bstd::error::ignored`] instead of dropping a must-handle error in `Result::ok`.
pub(super) fn snapshot_probe<'s>(snapshot: &'s crate::store::StoreSnapshot, key: blaze_drive::Key) -> Option<&'s [u8]> {
    match snapshot.get(key) {
        Ok(bytes) => bytes,
        Err(why) => {
            bstd::error::ignored(why, Ignore::SnapshotProbe);
            None
        }
    }
}

/// Virtual reservation for the reusable per-row walk scratch frame (`record_verified_made`,
/// `Walk::record_edges`, and unbuilt stub encoding). Reset before each use and trimmed above
/// [`WALK_ROW_SCRATCH_TRIM`] so walk-phase transient memory stays O(1) (Rule 18).
pub(super) const WALK_ROW_SCRATCH_FRAME: usize = 16 << 20;
pub(super) const WALK_ROW_SCRATCH_TRIM: usize = 4 << 20;
pub(super) const WALK_ROW_SCRATCH_KEEP: usize = 1 << 20;

/// Resets `scratch` for the next row and trims excess committed pages above
/// [`WALK_ROW_SCRATCH_TRIM`] back to [`WALK_ROW_SCRATCH_KEEP`] (Rule 18).
#[inline]
pub(super) fn reset_row_scratch(scratch: &mut Frame) {
    scratch.reset();
    if scratch.committed() > WALK_ROW_SCRATCH_TRIM {
        scratch.trim(WALK_ROW_SCRATCH_KEEP);
    }
}

/// Program root shape domain for `blaze build --release` / `--standalone`
/// (`start_list::ListName::of` -> `RootName::program`), distinct from `engine_start.rs`'s
/// `RUN_SHAPE` so `blaze build`'s release-profile code root and `blaze run`'s dev-profile code +
/// start-list root never overwrite or unroot each other.
pub(super) const BUILD_SHAPE: &str = "blaze build: the code of a program 1";

/// Disjoint program root shape domain for default JIT-on-call `blaze build`'s minimal boot tables
/// (`RunIds`, `NativeImage`, `BPG1` PGO), so default `blaze build` never overwrites or unroots
/// either `RUN_SHAPE`'s JIT code/start-list root or `BUILD_SHAPE`'s AOT release code root.
pub(super) const JIT_BUILD_SHAPE: &str = "blaze build: jit boot tables 1";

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
pub(super) struct ExportRootsKept {
    pub(super) program: Result<crate::store::roots::Rooted<crate::store::roots::Program>, crate::store::roots::RootError>,
    pub(super) toolchain: Result<Option<crate::store::roots::Rooted<crate::store::roots::Toolchain>>, crate::store::roots::RootError>,
}

/// Roots the program's reached non-toolchain code + `RunIds` table (`keep_program`) and any newly
/// emitted toolchain code (`keep_toolchain`) before the command's closing store commit.
pub(super) fn keep_export_roots<D: blaze_core::Driver>(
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

/// Selects the target [`ExportLtoMachine`] shared identically by `export_walk` (for `BLZLIR02`
/// preparation and keying) and `run_export_lto_phase` (for `BLZLIR02` lookup and SOTA emission)
/// so trusted builders never suffer a host-vs-portable `BLZLIR02` key mismatch (Rule 21, Rule 30).
#[inline]
pub(super) fn export_lto_machine(isa: blaze_emit::Isa) -> ExportLtoMachine {
    if crate::store::TRUSTED_BUILDER {
        // Trusted builders emit portable SOTA features so R2-published `std` + `bstd` SOTA
        // records run on every arm64 Mac/Linux machine without SIGILL.
        crate::own_process::portable_sota_machine(isa)
    } else {
        blaze_ladder::run::make_one::export_lto::ExportLtoOpts::for_export(isa).machine
    }
}

/// Flushes buffered parallel-worker `WorkerTypedBatch`es into `lent` in a single post-walk batch,
/// deduplicating repeated dependency/toolchain `Typed` keys across workers so the walk coordinator
/// performs zero synchronous CAS writes during parallel codegen (Rule 16).
pub(super) fn flush_worker_typed_batches<'a, D: blaze_core::Driver>(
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
pub(super) const MAX_DEP_BZIR_ATTEMPTED: usize = 131_072;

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
pub(super) struct DepBodyIrPool {
    inner: blaze_core::lock::ReadLock<DepBodyIrPoolInner>,
    shared: SharedAlloc<'static>,
}

impl DepBodyIrPool {
    pub(super) fn new_in(shared: SharedAlloc<'static>) -> Self {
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
    pub(super) fn try_claim(&self, item: ItemKey) -> bool {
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
    pub(super) fn insert_bytes(&self, item: ItemKey, data: &[u8]) {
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
    pub(super) fn get(&self, item: ItemKey) -> Option<blaze_own::Arc<Vec<u8, SharedAlloc<'static>>, SharedAlloc<'static>>> {
        let guard = self.inner.read();
        guard.bytes.get(&item).map(blaze_own::Arc::clone)
    }
}

/// Flushes buffered parallel-worker `core`/`std`/dependency `BZIR01` records into `Namespace::LOCAL`
/// in deterministic ascending key order (Rule 25), deduplicating keys and registering exact program /
/// toolchain GC roots without blocking the walk coordinator during parallel codegen (Rule 16).
pub(super) fn flush_dep_body_ir_puts<'a, D: blaze_core::Driver>(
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
pub(super) fn persist_worker_typed_batch<'a, D: blaze_core::Driver>(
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
pub(super) fn checkpoint_export_roots<D: blaze_core::Driver>(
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

/// How one walked row's entry bytes are held until assembly.
pub(super) enum RowOutcome {
    Keyed(CodeKey),
    Unkeyed(Vec<u8, SharedAlloc<'static>>),
    /// Unkeyed lightweight `BLZLRS01` LIR-only walk stub produced during `EmitMode::LirOnly` walks
    /// (zero throwaway `TierName::Reference` machine code emitted), together with its walk-captured
    /// `BLZLIR02` payload so export LTO never falls back to re-lowering (Rule 3). Stored in
    /// `SharedAlloc` so it is freed immediately when replaced by `LtoCached` or `Lto` before
    /// linking (never exhausts `export_frame`).
    LirStub {
        stub: Vec<u8, SharedAlloc<'static>>,
        lir: Option<Vec<u8, SharedAlloc<'static>>>,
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
pub(super) const LIR_STUB_PTR_DOMAIN: &str = "blaze build lir-only walk stub ptr 1";

#[inline]
pub(super) fn lir_stub_ptr_key(key: CodeKey) -> CodeKey {
    CodeKey(blaze_ids::ContentId::of(LIR_STUB_PTR_DOMAIN, &key.0.0))
}

/// Per-row inputs needed to derive a `BLZLIR02` key from a `BLZLRS01` `content_key` (Rule 21),
/// bit-for-bit identical to `HomeLtoCache::lir_key` and `parallel_walk::NativeLirKeySpec`.
#[derive(Clone, Copy)]
pub(super) struct LirKeyCtx<'a> {
    pub(super) producer_digest: [u8; 32],
    pub(super) machine: ExportLtoMachine,
    pub(super) symbol: CodeSymbol,
    pub(super) body_key: [u8; 32],
    pub(super) reads: &'a [blaze_ladder::body_ids::Read],
}

impl LirKeyCtx<'_> {
    #[inline]
    pub(super) fn key_for(&self, content_key: CodeKey) -> [u8; 32] {
        built_lir_cache_key(
            self.producer_digest,
            self.machine,
            self.symbol,
            content_key.0.0,
            self.body_key,
            self.reads,
        )
    }
}

/// Builds the [`LirKeyCtx`] for walk `row` when stepping a keyed `RowKind::Instance` under
/// `EmitMode::LirOnly` (matching `HomeLtoCache::lir_key` and `Walk::key_row`).
pub(super) fn lir_key_ctx_for<'i>(
    walk: &Walk<'_>,
    row: usize,
    ids: &'i crate::run_ids::RunIds<'_>,
    lto_lir_capture: Option<(ExportLtoMachine, [u8; 32], EmitMode)>,
) -> Option<LirKeyCtx<'i>> {
    let (machine, producer_digest, EmitMode::LirOnly) = lto_lir_capture? else {
        return None;
    };
    if walk.kind(row) != RowKind::Instance {
        return None;
    }
    let tabled = walk.tabled(row);
    let body = ids.body_check(tabled)?;
    if body.reads.is_empty() {
        return None;
    }
    Some(LirKeyCtx {
        producer_digest,
        machine,
        symbol: walk.symbol(row),
        body_key: body.key.0,
        reads: body.reads,
    })
}

/// [`blaze_ladder::code_records::CodeStore`] wrapper enforcing atomic write-before-publish,
/// GC re-rooting, and `BZCE` isolation during `EmitMode::LirOnly` walks (Rules 3, 21, 51):
/// - Real `CodeRecord`, static, and TLS entries (`lir_only_instance == false`) pass straight
///   through under their regular `CodeKey` and never resolve `BLZLRS01` stubs.
/// - `BLZLRS01` stubs (`lir_only_instance == true`) persist their paired `BLZLIR02` payload via
///   [`HomeCodeStore::put_lir_payload`] BEFORE writing `BLZLRS01` and BEFORE pointing
///   [`lir_stub_ptr_key(key)`], under `Walk::end`'s exact `CodeClass`.
/// - On read (`pointed(key)` when `lir_only_instance == true`), probes ONLY
///   `lir_stub_ptr_key(key)` (never accepting a `BZCE` from `blaze test`/`run`), verifies &
///   re-roots the paired `BLZLIR02` via [`HomeCodeStore::has_and_reach_code`] in O(1), and
///   returns `Ok(None)` if `BLZLIR02` is absent (self-healing legacy dirty stores cleanly).
pub(super) struct LirOnlyCodeStore<'s, 'm, 'k, 'l, D: blaze_core::Driver> {
    inner: &'s mut HomeCodeStore<'m, D>,
    lir_only_instance: bool,
    lir_key_ctx: Option<LirKeyCtx<'k>>,
    pending_lir: Option<(Option<[u8; 32]>, &'l [u8])>,
    resolved_lir_key: core::cell::Cell<Option<[u8; 32]>>,
    last_missed_ptr: core::cell::Cell<Option<CodeKey>>,
    intercepted_stub: Option<CodeKey>,
    #[cfg(test)]
    plant_stub_before_lir: bool,
}

impl<'s, 'm, 'k, 'l, D: blaze_core::Driver> LirOnlyCodeStore<'s, 'm, 'k, 'l, D> {
    pub(super) fn new(
        inner: &'s mut HomeCodeStore<'m, D>,
        lir_only_instance: bool,
        lir_key_ctx: Option<LirKeyCtx<'k>>,
    ) -> Self {
        Self {
            inner,
            lir_only_instance,
            lir_key_ctx,
            pending_lir: None,
            resolved_lir_key: core::cell::Cell::new(None),
            last_missed_ptr: core::cell::Cell::new(None),
            intercepted_stub: None,
            #[cfg(test)]
            plant_stub_before_lir: false,
        }
    }

    #[inline]
    pub(super) fn stage_lir(&mut self, precomputed_key: Option<[u8; 32]>, bytes: &'l [u8]) {
        self.pending_lir = Some((precomputed_key, bytes));
    }

    #[inline]
    pub(super) fn resolved_lir_key(&self) -> Option<[u8; 32]> {
        self.resolved_lir_key.get()
    }

    #[cfg(test)]
    pub(super) fn plant_stub_before_lir_for_test(&mut self) {
        self.plant_stub_before_lir = true;
    }
}

impl<D: blaze_core::Driver> blaze_ladder::code_records::CodeStore for LirOnlyCodeStore<'_, '_, '_, '_, D> {
    fn get(&self, key: CodeKey) -> Result<Option<&[u8]>, blaze_ladder::code_records::StoreError> {
        if self.lir_only_instance {
            if self.last_missed_ptr.get() == Some(key) {
                return Ok(None);
            }
            return match self.inner.get(key)? {
                Some(bytes) if bytes.starts_with(LIR_STUB_MAGIC) => Ok(Some(bytes)),
                Some(_) | None => Ok(None),
            };
        }
        self.inner.get(key)
    }

    fn put(
        &mut self,
        class: blaze_ladder::code_records::CodeClass,
        key: CodeKey,
        bytes: &[u8],
    ) -> Result<(), blaze_ladder::code_records::StoreError> {
        use blaze_ladder::code_records::StoreError;

        if bytes.starts_with(LIR_STUB_MAGIC) {
            #[cfg(test)]
            let skip_lir = self.plant_stub_before_lir;
            #[cfg(not(test))]
            let skip_lir = false;
            if !skip_lir {
                let (precomputed_key, lir_bytes) = self.pending_lir.take().ok_or(StoreError::Failed {
                    key,
                    what: "BLZLRS01 stub put without staged BLZLIR02 payload (engine_export.rs `LirOnlyCodeStore::put`)",
                })?;
                let lir_key = match precomputed_key {
                    Some(k) => k,
                    None => self
                        .lir_key_ctx
                        .ok_or(StoreError::Failed {
                            key,
                            what: "BLZLRS01 stub put without LirKeyCtx to derive BLZLIR02 key (engine_export.rs `LirOnlyCodeStore::put`)",
                        })?
                        .key_for(key),
                };
                // Write-before-publish (Rules 3, 51): persist `BLZLIR02` BEFORE `BLZLRS01` and its pointer.
                self.inner.put_lir_payload(class, CodeKey(blaze_ids::ContentId(lir_key)), lir_bytes)?;
                self.resolved_lir_key.set(Some(lir_key));
            }
            self.inner.put(class, key, bytes)?;
            self.intercepted_stub = Some(key);
            return Ok(());
        }
        self.intercepted_stub = None;
        self.inner.put(class, key, bytes)
    }

    fn pointed(&self, key: CodeKey) -> Result<Option<CodeKey>, blaze_ladder::code_records::StoreError> {
        if self.lir_only_instance {
            if let Some(target) = self.inner.pointed(lir_stub_ptr_key(key))?
                && let Some(ctx) = self.lir_key_ctx
            {
                let lir_key = ctx.key_for(target);
                if self.inner.has_and_reach_code(CodeKey(blaze_ids::ContentId(lir_key)))? {
                    self.resolved_lir_key.set(Some(lir_key));
                    self.last_missed_ptr.set(None);
                    return Ok(Some(target));
                }
            }
            self.last_missed_ptr.set(Some(key));
            return Ok(None);
        }
        self.inner.pointed(key)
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
pub(super) fn found_outcome<D: blaze_core::Driver>(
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
pub(super) fn is_closed_lir_stub(tabled: ItemKey, name: &[u8], entry: &[u8], ids: &crate::run_ids::RunIds<'_>) -> bool {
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
pub(super) fn record_verified_any(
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
pub(super) fn record_verified_made(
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
pub(super) fn walk_edge_cache_ptr_key(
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
pub(super) fn walk_edge_cache_rec_key(bytes: &[u8]) -> blaze_cas::Key {
    let mut h = blaze_ids::Hasher::new(EXPORT_VERIFIED_DOMAIN);
    h.part(b"BLZCEG01:rec");
    h.update(bytes);
    blaze_cas::Key(h.finish())
}

/// Returns `true` iff a completed zero-read row (static or thread-local) touches ONLY settled
/// `Toolchain`/`Dependency` items across its own `tabled` key and every declared child row.
pub(super) fn is_zero_read_row_closed(walk: &Walk<'_>, row: usize, ids: &crate::run_ids::RunIds<'_>) -> bool {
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
    let already_current = match lent.pointed(tag, &ptr_key) {
        Ok(Some(cur)) => cur == rec_key,
        Ok(None) | Err(blaze_cas::plain::LentError::TargetGone { .. }) => false,
        Err(why) => return Err(box_err(ExportCliError::KeepStore { class: "walk edge cache point", why }, heap)),
    };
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
pub(super) struct WalkEdgeRecorder<'a> {
    pub(super) prev: WalkEdgeCache<'a>,
    pub(super) prev_closed_only: bool,
    pub(super) next_full: WalkEdgeCache<'a>,
    pub(super) next_closed: WalkEdgeCache<'a>,
    closed_unders: Set<[u8; 32], FixedState, Alloc<'a>>,
}

impl<'a> WalkEdgeRecorder<'a> {
    #[expect(clippy::too_many_arguments, reason = "loads prior BLZCEG01 edge cache scoped by exact cert or closed crates digest")]
    pub(super) fn load_in<D: blaze_core::Driver>(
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
    pub(super) fn record_row(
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
    pub(super) fn save_into<D: blaze_core::Driver>(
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

/// Probes `shared_front` non-blockingly for a cached `BZFZ`/`BZHV` frozen head containing an
/// extended `BZHV` [`HeadView`] for `item` (never holding a singleflight claim on miss).
pub(super) fn probe_shared_extended_head<'n>(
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

/// Domain separator for persisted `BZTV` verified-entry cache pointers on `blaze build`.
pub(super) const EXPORT_VERIFIED_DOMAIN: &str = "blaze build verified cache 1";

/// Single shared Pillar #1 `UnifiedCatalog` / `MonoWorker` (`BZIR01`) lowering path used by both
/// serial ramp-up (`ExportUnifiedState::try_make`) and parallel workers
/// (`ExportWorkerFactory::try_make_unified`, Rule 30).
#[expect(clippy::too_many_arguments, reason = "shared Pillar #1 unified BZIR01 lowering over snapshot, dep pool, shared front, builder, and reusable frames")]
pub(super) fn try_make_unified_impl<'n>(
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
        |key| snapshot_probe(snapshot, key),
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
            |key| snapshot_probe(snapshot, key),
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
            let Some(machine) = lto_machine else {
                stats.record_fallback();
                return UnifiedMakeOutcome::Fallback;
            };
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
            let sf = match scratch_frame_slot.as_mut() {
                Some(f) => f,
                None => match Frame::with_reserve(4 << 20, bstd::mem::Tag::Other) {
                    Ok(f) => scratch_frame_slot.insert(f),
                    Err(_) => {
                        stats.record_fallback();
                        return UnifiedMakeOutcome::Fallback;
                    }
                },
            };
            sf.reset();
            let sc_erased = Erased::new(&*sf);
            if blaze_ladder::run::make_one::export_lto::prepare_built_lir_in_place(
                &mut built,
                machine,
                sc_erased.handle(),
            )
            .is_err()
            {
                stats.record_fallback();
                return UnifiedMakeOutcome::Fallback;
            }
            let Some(encoded_lir) = blaze_ladder::run::make_one::export_lto::encode_built_lir(
                &built,
                &[],
                shared,
            ) else {
                stats.record_fallback();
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
                stats.record_fallback();
                return UnifiedMakeOutcome::Fallback;
            };
            entry.clear();
            entry.extend_from_slice(stub.as_slice());
            UnifiedMakeOutcome::Made { captured_lir: Some(encoded_lir) }
        }
    }
}

/// Reusable Pillar #1 `UnifiedCatalog` / `MonoWorker` (`BZIR01`) fast-path state for `blaze build`.
/// Holds zero-copy CAS access (`SyncTypedFrom` + `StoreSnapshot`), builder settings, a lazily
/// reserved per-function bump frame reset in O(1), optional `BLZLIR02` side-car capture for
/// `EmitMode::LirOnly`, and exact `unified_hits` vs. `legacy_fallback` telemetry.
pub(super) struct ExportUnifiedState<'h, 't, 'n> {
    sync_typed: crate::engine_body_record::SyncTypedFrom<'t>,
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

impl<'h, 't, 'n> ExportUnifiedState<'h, 't, 'n> {
    #[expect(clippy::too_many_arguments, reason = "constructs Pillar #1 unified export state over read-only snapshot, dep BZIR01 pool, shared front, and builder settings")]
    pub(super) fn new(
        sync_typed: crate::engine_body_record::SyncTypedFrom<'t>,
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

    pub(super) fn set_emit_mode(&mut self, mode: EmitMode, lto_machine: Option<ExportLtoMachine>) {
        self.emit_mode = mode;
        self.lto_machine = lto_machine;
    }

    pub(super) fn take_captured_lir(&mut self) -> Option<Vec<u8, SharedAlloc<'static>>> {
        self.captured_lir.take()
    }

    pub(super) fn take_hit_program_bzir(&mut self) -> Option<blaze_cas::Key> {
        self.hit_program_bzir.take()
    }

    pub(super) fn merge_stats(&mut self, other: crate::run_parent::UnifiedFastPathStats) {
        self.stats.merge(other);
    }

    pub(super) fn stats(&self) -> crate::run_parent::UnifiedFastPathStats {
        self.stats
    }

    /// Attempts to lower `(tabled, name)` directly from zero-copy mmap'd `BZIR01` bytes (or
    /// `DepBodyIrPool`) via `UnifiedCatalog` + `MonoWorker`.
    pub(super) fn try_make(&mut self, tabled: ItemKey, name: &[u8], entry: &mut AVec<'_, u8>) -> bool {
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
pub(super) struct LazyVerifyMaker<'m, 'n, 's, 'e, 'i, 'id, 'v, 'u, 'uh, 'ut, 'c> {
    pub(super) maker: &'m mut Maker<'n, crate::run_ids::Runnable, SharedTyping<crate::engine_body_record::StoreTyped<'n>>>,
    pub(super) shared: &'s SharedLazyFrontHandle,
    pub(super) enclosers: &'e crate::test_drive::suite_cache::LocalEnclosers,
    pub(super) ids: &'i crate::run_ids::RunIds<'id>,
    pub(super) verified: &'v mut crate::test_cache::VerifiedCache,
    pub(super) unified: Option<&'u mut ExportUnifiedState<'uh, 'ut, 'n>>,
    pub(super) clock: &'c bstd::clock::Clock,
    pub(super) prepared: bool,
    pub(super) uncached_verifies: usize,
    pub(super) verify_ns: u64,
    pub(super) last_verified_closed: Option<bool>,
}

impl<'m, 'n, 's, 'e, 'i, 'id, 'v, 'u, 'uh, 'ut, 'c> LazyVerifyMaker<'m, 'n, 's, 'e, 'i, 'id, 'v, 'u, 'uh, 'ut, 'c> {
    pub(super) fn ensure_prepared(&mut self) {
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

    pub(super) fn take_captured_lir(&mut self) -> Option<Vec<u8, SharedAlloc<'static>>> {
        self.unified
            .as_deref_mut()
            .and_then(|u| u.take_captured_lir())
            .or_else(|| self.maker.take_captured_lir())
    }
}

impl blaze_ladder::body_ids::Make for LazyVerifyMaker<'_, '_, '_, '_, '_, '_, '_, '_, '_, '_, '_> {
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
        let began = self.clock.now();
        self.ensure_prepared();
        let verdict = self.maker.verify(tabled, name, entry)?;
        if matches!(verdict, Some(blaze_ladder::code_records::reads::Verdict::Holds)) {
            let is_closed = record_verified_any(self.verified, key, under, tabled, name, entry, self.ids);
            self.last_verified_closed = Some(is_closed);
        }
        let elapsed = self
            .clock
            .now()
            .since(began)
            .map_or(0, |d| u64::try_from(d.as_nanos()).unwrap_or(u64::MAX));
        self.verify_ns = self.verify_ns.saturating_add(elapsed);
        Ok(verdict)
    }
}

/// Coordinator-side `Walk::begin` verifier that ONLY checks `VerifiedCache` in O(1) and defers
/// every cache miss onto the parallel worker pool via [`crate::parallel_walk::NativeVerifyCandidate`].
/// Holds no `&mut Maker`, statically preventing synchronous `Maker::verify` / `SharedTyping::check_one`
/// stalls on the coordinator thread (Rule 16).
pub(super) struct DeferredVerifyMaker<'v> {
    pub(super) verified: &'v crate::test_cache::VerifiedCache,
    pub(super) shared: SharedAlloc<'static>,
    pub(super) deferred: Option<crate::parallel_walk::NativeVerifyCandidate>,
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

/// Zero-IO [`blaze_ladder::code_records::CodeStore`] passed to [`Walk::finish`] when completing a
/// worker-verified cache hit (`NativeWorkerSuccess::VerifiedHit`): the entry and its pointer are
/// already persisted and rooted in `HomeCodeStore` from `begin_row`, so `Walk::finish` advances
/// `Walk` directly from `How::Making` to `How::Done` without a second `CodeStore::get` or a
/// redundant `Walk::abandon` + `Walk::begin` re-key/re-walk (Rule 16).
pub(super) struct VerifiedHitNoopStore;

impl blaze_ladder::code_records::CodeStore for VerifiedHitNoopStore {
    fn get(&self, key: CodeKey) -> Result<Option<&[u8]>, blaze_ladder::code_records::StoreError> {
        Err(blaze_ladder::code_records::StoreError::Failed {
            key,
            what: "unexpected CodeStore::get inside VerifiedHitNoopStore (engine_export.rs)",
        })
    }

    fn put(
        &mut self,
        _class: blaze_ladder::code_records::CodeClass,
        _key: CodeKey,
        _bytes: &[u8],
    ) -> Result<(), blaze_ladder::code_records::StoreError> {
        Ok(())
    }

    fn pointed(&self, key: CodeKey) -> Result<Option<CodeKey>, blaze_ladder::code_records::StoreError> {
        Err(blaze_ladder::code_records::StoreError::Failed {
            key,
            what: "unexpected CodeStore::pointed inside VerifiedHitNoopStore (engine_export.rs)",
        })
    }

    fn point(
        &mut self,
        _class: blaze_ladder::code_records::CodeClass,
        _key: CodeKey,
        _content: CodeKey,
    ) -> Result<(), blaze_ladder::code_records::StoreError> {
        Ok(())
    }
}

/// Records `key` at `row_lir_keys[row]`, growing with `None` as needed.
#[inline]
pub(super) fn set_row_lir_key(row_lir_keys: &mut Vec<Option<[u8; 32]>, SharedAlloc<'static>>, row: usize, key: [u8; 32]) {
    if row >= row_lir_keys.len() {
        row_lir_keys.resize(row.saturating_add(1), None);
    }
    if let Some(slot) = row_lir_keys.get_mut(row) {
        *slot = Some(key);
    }
}

/// Steps one walk row serially using [`Walk::begin_from_cached_edges`] for `O(deg)` cached
/// frontier expansion (zero `CodeStore::get` / zero `verify_keyed`), falling through to
/// `Order::make` + atomic write-before-publish [`LirOnlyCodeStore`] + [`Walk::finish`] only on
/// cache miss or stale reads (Rule 30, Rule 51).
#[expect(clippy::too_many_arguments, reason = "steps one walk row serially with WalkEdgeCache, LirOnlyCodeStore write-before-publish, and reusable made buffer")]
pub(super) fn step_row_serial_with_edges<'a, D: blaze_core::Driver>(
    walk: &mut Walk<'a>,
    row: usize,
    ids: &dyn blaze_ladder::body_ids::BodyIds,
    codes: &mut HomeCodeStore<'_, D>,
    lir_only_instance: bool,
    lir_key_ctx: Option<LirKeyCtx<'_>>,
    builder: &blaze_ladder::code_records::Builder,
    verify_maker: &mut LazyVerifyMaker<'_, '_, '_, '_, '_, '_, '_, '_, '_, '_, '_>,
    proof: &crate::run_ids::Runnable,
    edge_cache: &WalkEdgeCache<'_>,
    most: usize,
    scratch: &mut Scratch<'a>,
    made_buf: &mut AVec<'_, u8>,
) -> Result<
    (Stepped, bool, Option<[u8; 32]>, Option<Vec<u8, SharedAlloc<'static>>>),
    blaze_ladder::body_ids::WalkError<RunError>,
> {
    made_buf.clear();
    let hits_before = walk.edge_cache_hits();
    let begun = {
        let mut store = LirOnlyCodeStore::new(codes, lir_only_instance, lir_key_ctx);
        let res = walk.begin_from_cached_edges(
            row,
            ids,
            &mut store,
            builder,
            &builder.producer,
            verify_maker,
            &body_ids::EntryForm,
            edge_cache,
            most,
            scratch,
        )?;
        let resolved_lir = store.resolved_lir_key();
        match res {
            blaze_ladder::body_ids::Begun::Stepped(one) => Ok((one.stepped, resolved_lir)),
            blaze_ladder::body_ids::Begun::Make(pend) => Err(pend),
        }
    };
    let pend = match begun {
        Ok((stepped, resolved_lir)) => {
            return Ok((stepped, walk.edge_cache_hits() > hits_before, resolved_lir, None));
        }
        Err(pend) => pend,
    };
    if let Err(why) = pend.order().make(verify_maker, proof, walk.name(row), made_buf) {
        let _ = verify_maker.take_captured_lir();
        let _ = walk.abandon::<RunError>(pend);
        return Err(why);
    }
    let captured_lir = verify_maker.take_captured_lir();
    let (stepped, resolved_lir) = {
        let mut store = LirOnlyCodeStore::new(codes, lir_only_instance, lir_key_ctx);
        if let Some(lir_slice) = captured_lir.as_deref() {
            store.stage_lir(None, lir_slice);
        }
        let one = walk.finish(
            pend,
            made_buf.as_slice(),
            ids,
            &mut store,
            &body_ids::EntryForm,
            most,
            scratch,
        )?;
        (one.stepped, store.resolved_lir_key())
    };
    Ok((stepped, false, resolved_lir, captured_lir))
}

/// Bounded periodic CAS flusher for `walk_remaining_parallel` (Rules 3, 18).
///
/// Tracks staged `CodeRecord` and spilled `BLZLIR02` puts in `unflushed_puts` and commits `Lent`
/// every `batch` puts (and on walk exit). Committing `Lent` on the coordinator thread is safe
/// while parallel workers hold `StoreSnapshot`: `Snapshot` owns cloned `Arc`-backed segment
/// mappings and `ArenaView`s, while `Lent::commit` appends immutable segments and keeps any
/// lent arena alive.
pub(super) struct ExportPutFlusher {
    batch: usize,
    pub(super) unflushed_puts: usize,
}

impl ExportPutFlusher {
    pub(super) const fn new(batch: usize) -> Self {
        Self { batch: if batch == 0 { 1 } else { batch }, unflushed_puts: 0 }
    }

    /// Records `added` newly staged puts and commits `lent` once `unflushed_puts >= self.batch`.
    /// Returns `Ok(true)` when a `lent.commit()` was performed, `Ok(false)` otherwise.
    pub(super) fn record_and_maybe_flush<D: blaze_core::Driver>(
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
    pub(super) fn flush<D: blaze_core::Driver>(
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
