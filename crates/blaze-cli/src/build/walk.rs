//! Reachability walk phase for standalone AOT `blaze build` (`--aot-experimental`):
//! deterministic LPT root seeding, serial-to-parallel reachability walk (`walk_remaining_parallel`),
//! proc-macro runner bridging for parallel workers, unbuilt-stub generation/reporting, and
//! [`run_export_walk_phase`] over [`WalkInputs`] and [`WalkState`].

use core::fmt;

use blaze_code::record::{CodeRecord, CodeView, NO_TARGET, Site, SiteKind, Symbol as CodeSymbol};
use blaze_export::{Entry, InitStatic};
use blaze_hash::{FixedState, Map, MapOpts};
use blaze_ladder::body_ids::{self, BodyIds as _, LIR_STUB_MAGIC, RowKind, Scratch, Stepped, Walk};
use blaze_ladder::front2::program::lazy::SharedLazyFrontHandle;
use blaze_ladder::run::RunError;
use blaze_ladder::run::closure::SharedTyping;
use blaze_ladder::run::make_one::export_lto::ExportLtoMachine;
use blaze_ladder::run::make_one::{EmitMode, MOST_WALKED, Maker, RecordsProgram, Typing};
use blaze_ladder::run::special::{EntryForm, Roots};
use blaze_own::{AString, AVec, Alloc, Erased, SharedAlloc, String, Vec};
use blaze_typeck::ItemKey;
use bstd::Cx;
use bstd::mem::Frame;
use bstd::out::Out;

use crate::body_types::TreesSeen;
use crate::code_store::HomeCodeStore;
use crate::compile_stats::CompileTopStats;
use crate::phases::Phases;
use crate::{CliError, program, run_names};

use super::assemble::{build_crate_name_map, crate_of_item, format_symbol_name_fast};
use super::error::*;
use super::report_build_activity;
use super::walk_cache::*;

/// Cold misses handled serially before spinning up parallel codegen workers so warm no-op builds
/// and single-function edits pay zero worker/frame startup overhead.
pub(super) const EXPORT_PAR_MIN_MISSES: usize = 4;
pub(super) const EXPORT_PROCS_WAIT: core::time::Duration = core::time::Duration::from_secs(60);

/// Bounded number of newly staged `CodeRecord` / `BLZLIR02` puts accumulated during
/// `walk_remaining_parallel` before committing `Lent` so mid-walk cancellation, deadline, or
/// panic never discards minutes of freshly compiled records (Rule 18).
pub(super) const EXPORT_PUT_FLUSH_BATCH: usize = 4096;

/// Extracts the trimmed UTF-8 diagnostic reason embedded in an unbuilt stub's `CodeRecord` relro.
pub(super) fn unbuilt_stub_reason(bytes: &[u8]) -> &str {
    CodeView::read(bytes)
        .ok()
        .and_then(|v| core::str::from_utf8(v.relro()).ok())
        .map(str::trim_end)
        .filter(|s| !s.is_empty())
        .unwrap_or("<unreadable unbuilt stub>")
}

/// Immediately reports every [`RowOutcome::UnbuiltStub`] in `outcomes[start..]` on `err`,
/// naming its walk row, formatted Rust symbol name, and exact stub reason from its relro payload.
#[inline(never)]
#[expect(clippy::too_many_arguments, reason = "reports unbuilt stub rows with formatted symbol names over walk, maker, records, crate list, err stream, and heap")]
pub(super) fn report_unbuilt_stubs<'n, G, T>(
    cx: &Cx,
    walk: &Walk<'_>,
    outcomes: &[RowOutcome],
    start: usize,
    maker: &Maker<'n, G, T>,
    records: &'n blaze_ladder::front2::source::Records<'n>,
    list: &blaze_world::crate_list::CrateList<'_>,
    err: &Out,
    watch: &dyn blaze_screen::Watch,
    heap: &'static blaze_own::Heap,
) -> Result<(), CliError>
where
    G: blaze_ladder::body_ids::Grant,
    T: Typing<RecordsProgram<'n>>,
{
    let Some(slice) = outcomes.get(start..) else {
        return Ok(());
    };
    if !slice.iter().any(|o| matches!(o, RowOutcome::UnbuiltStub(_))) {
        return Ok(());
    }
    watch.see(blaze_screen::Step::Says);
    let crate_names = build_crate_name_map(list, heap.alloc());
    let out_frame = Frame::with_reserve(16 << 20, bstd::mem::Tag::Other)
        .map_err(|_| box_err(ExportCliError::Frame, heap))?;
    let out_erased = Erased::new(&out_frame);
    let out_bump = out_erased.bump();
    let mut sym_frame = Frame::with_reserve(16 << 20, bstd::mem::Tag::Other)
        .map_err(|_| box_err(ExportCliError::Frame, heap))?;
    let mut sym_name_buf: AString<'_> = String::new_in(heap.alloc());
    let mut item_paths: Map<ItemKey, Option<&str>, FixedState, Alloc<'_>> =
        Map::new(MapOpts { hasher: FixedState, alloc: heap.alloc(), capacity: Some(16) });
    let mut lib_paths: Map<ItemKey, Option<&str>, FixedState, Alloc<'_>> =
        Map::new(MapOpts { hasher: FixedState, alloc: heap.alloc(), capacity: Some(16) });
    for (offset, outcome) in slice.iter().enumerate() {
        let RowOutcome::UnbuiltStub(bytes) = outcome else {
            continue;
        };
        let row = start + offset;
        let reason = unbuilt_stub_reason(bytes.as_slice());
        let name = format_symbol_name_fast(
            walk.symbol(row),
            walk.tabled(row),
            walk.name(row),
            maker,
            records,
            &crate_names,
            &mut item_paths,
            &mut lib_paths,
            &mut sym_name_buf,
            &mut sym_frame,
            out_bump,
        );
        err.line(cx, format_args!("warning: unbuilt stub [row {row}] `{name}`: {reason}"))?;
    }
    Ok(())
}

/// Maximum message length embedded in an unbuilt-function trap stub (fits in AArch64 `movz w2`).
const MAX_STUB_MSG: usize = 512;

/// Builds a canonical position-free `CodeRecord` for an unbuilt cold callee that writes `message`
/// to stderr (fd 2) and terminates with exit status 125 (`program::NOT_RUN`). All transient
/// formatting and `CodeRecord` construction live in `row_scratch` (reset before use) and the
/// exact encoded stub bytes are returned in `SharedAlloc`, touching neither `standing.frame` nor
/// `export_frame`.
pub(super) fn make_unbuilt_stub_record(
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
pub(super) fn entry_of_roots(roots: &Roots<'_>) -> Entry {
    if let Some(shim) = roots.shim() {
        return Entry::LangStart { lang_start: shim.lang_start.symbol, main: shim.main.symbol };
    }
    match roots.form {
        EntryForm::Unit => Entry::RustMain { main: roots.entry },
        EntryForm::CMain | EntryForm::Comptime => Entry::CMain { main: roots.entry },
        EntryForm::Hosted => Entry::Hosted { start: roots.entry },
    }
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
            unreachable!("INVARIANT: a proc-macro answer channel is closed only by its server after it stops serving (build/walk.rs)")
        }
        Err(bstd::sync::chan::SendError::Full { .. }) => unreachable!("INVARIANT: `send` waits for room; only `try_send` is refused as full (bstd chan.rs)"),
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
                return Err("no proc-macro runner: export worker channel closed before request was taken (build/walk.rs)");
            }
            match self.procs_answer.recv(&waiting) {
                Ok(Ok(runner)) => Ok(runner),
                Ok(Err(why)) => Err(self.frame.alloc_str(why.as_str())),
                Err(_) => Err("no proc-macro runner: export worker channel closed or timed out awaiting answer (build/walk.rs)"),
            }
        })
    }
}

/// Shared [`crate::parallel_walk::WorkerMakerFactory`] for native AOT walks in `build/walk.rs`.
struct ExportWorkerFactory<'c, 'f, 't, 'b> {
    clock: &'c bstd::clock::Clock,
    root: &'c bstd::fs::Dir<bstd::fs::ReadWrite>,
    crates: run_names::RunCrates<'f>,
    sync_typed: crate::engine_body_record::SyncTypedFrom<'t>,
    dep_bzir_pool: Option<&'c DepBodyIrPool>,
    impl_shelf: Option<&'c dyn blaze_ladder::front2::buckets::ShelfSource>,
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

impl<'c, 'f, 't, 'b> ExportWorkerFactory<'c, 'f, 't, 'b> {
    #[expect(clippy::too_many_arguments, reason = "constructs export worker factory over shared read-only program handles")]
    fn new(
        clock: &'c bstd::clock::Clock,
        root: &'c bstd::fs::Dir<bstd::fs::ReadWrite>,
        crates: run_names::RunCrates<'f>,
        sync_typed: crate::engine_body_record::SyncTypedFrom<'t>,
        dep_bzir_pool: Option<&'c DepBodyIrPool>,
        impl_shelf: Option<&'c dyn blaze_ladder::front2::buckets::ShelfSource>,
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
            clock,
            root,
            crates,
            sync_typed,
            dep_bzir_pool,
            impl_shelf,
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

    fn poll_procs(&self, cx: &Cx, procs: &dyn crate::job_texts::ProcsByNeed<'_>) {
        let shared = self.heap.shared();
        while let Ok(worker_id) = self.procs_asked.try_recv() {
            let answer: ExportProcsAnswer =
                procs.procs().map_err(|why| export_err_string(format_args!("{why}"), shared));
            if let Some(ch) = self.procs_answers.get(worker_id) {
                let by = cx.until(bstd::Deadline::after(
                    self.clock.now().since_start(),
                    crate::parallel_walk::HAND_WAIT,
                ));
                if let Err(stopped) = hand_procs_answer(ch, &by, answer) {
                    bstd::error::ignored(stopped, Ignore::ProcsAnswerNotTaken);
                }
            }
        }
    }
}

impl<'c, 'f, 't, 'b> crate::parallel_walk::WorkerMakerFactory for ExportWorkerFactory<'c, 'f, 't, 'b> {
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
                self.impl_shelf,
                frame,
            )
        } else {
            run_names::names_in(wcx, self.root, self.crates, crate::job_texts::Procs::None, seen, self.impl_shelf, frame)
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
        if snapshot_probe(self.crates.snapshot(), blaze_drive::Key(ir_key.0)).is_some() {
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

    fn close_coordinator(&self) {
        self.procs_asked.close();
        for ch in self.procs_answers.iter() {
            ch.close();
        }
    }
}

/// Finishes walking the remaining rows of `walk` (`*next_row..`) using `worker_count` parallel
/// codegen workers on `cx.scope()`, delegating scheduling, epoch budgets, panic isolation, and
/// live per-item progress to [`crate::parallel_walk::run_native_walk`] (Rule 30).
#[expect(clippy::too_many_arguments, reason = "parallel reachability walk borrows every phase state directly")]
pub(super) fn walk_remaining_parallel<'a, 'f, 'p, 'n, 'uh, 'ut, D: blaze_core::Driver>(
    cx: &Cx,
    clock: &bstd::clock::Clock,
    root: &bstd::fs::Dir<bstd::fs::ReadWrite>,
    crates: run_names::RunCrates<'_>,
    sync_typed: crate::engine_body_record::SyncTypedFrom<'_>,
    dep_bzir_pool: &DepBodyIrPool,
    shared_front: &SharedLazyFrontHandle,
    impl_shelf: Option<&dyn blaze_ladder::front2::buckets::ShelfSource>,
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
    row_lir_keys: &mut Vec<Option<[u8; 32]>, SharedAlloc<'static>>,
    pending_typed_batches: &mut Vec<crate::engine_body_record::WorkerTypedBatch, SharedAlloc<'static>>,
    pending_body_ir_puts: &mut Vec<crate::parallel_walk::NativeDepBodyIr, SharedAlloc<'static>>,
    dep_typed_program: &mut AVec<'a, blaze_cas::Key>,
    dep_typed_toolchain: &mut AVec<'a, blaze_cas::Key>,
    maker: &mut Maker<'n, crate::run_ids::Runnable, SharedTyping<crate::engine_body_record::StoreTyped<'n>>>,
    unified: &mut ExportUnifiedState<'uh, 'ut, 'n>,
    verified: &mut crate::test_cache::VerifiedCache,
    edge_recorder: &mut WalkEdgeRecorder<'a>,
    scratch: &mut Scratch<'a>,
    outcomes: &mut AVec<'a, RowOutcome>,
    compiled: &mut usize,
    cached: &mut usize,
    unkeyed: &mut usize,
    stubs: &mut usize,
    verify_ns: &mut u64,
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
        clock,
        root,
        crates,
        sync_typed,
        Some(dep_bzir_pool),
        impl_shelf,
        builder,
        maker_entry,
        maker_start,
        lto_lir_mode,
        worker_count,
        heap,
    );

    struct ExportWalkHost<'h, 'a, 'f, 'n, 'uh, 'ut, 'c, 'i, 'l, 'p, 'fc, 'ft, 'fb, D: blaze_core::Driver> {
        start_row: usize,
        root_count: usize,
        used_parallel: bool,
        factory: &'h ExportWorkerFactory<'fc, 'f, 'ft, 'fb>,
        procs: &'h dyn crate::job_texts::ProcsByNeed<'p>,
        snapshot: &'h crate::store::StoreSnapshot,
        dep_bzir_pool: &'h DepBodyIrPool,
        shared_front: &'h SharedLazyFrontHandle,
        list: &'h blaze_world::crate_list::CrateList<'l>,
        ids: &'h crate::run_ids::RunIds<'i>,
        builder: &'h blaze_ladder::code_records::Builder,
        walk: &'h mut Walk<'a>,
        lent: &'h blaze_cas::plain::Lent<D, crate::store::plain_place::StoreAlloc>,
        codes: &'h mut HomeCodeStore<'c, D>,
        row_lir_keys: &'h mut Vec<Option<[u8; 32]>, SharedAlloc<'static>>,
        pending_typed_batches: &'h mut Vec<crate::engine_body_record::WorkerTypedBatch, SharedAlloc<'static>>,
        pending_body_ir_puts: &'h mut Vec<crate::parallel_walk::NativeDepBodyIr, SharedAlloc<'static>>,
        dep_typed_program: &'h mut AVec<'a, blaze_cas::Key>,
        dep_typed_toolchain: &'h mut AVec<'a, blaze_cas::Key>,
        maker: &'h mut Maker<'n, crate::run_ids::Runnable, SharedTyping<crate::engine_body_record::StoreTyped<'n>>>,
        unified: &'h mut ExportUnifiedState<'uh, 'ut, 'n>,
        verified: &'h mut crate::test_cache::VerifiedCache,
        edge_recorder: &'h mut WalkEdgeRecorder<'a>,
        scratch: &'h mut Scratch<'a>,
        made_buf: AVec<'static, u8>,
        outcomes: &'h mut AVec<'a, RowOutcome>,
        par_outcomes: AVec<'static, Option<RowOutcome>>,
        pending_rows: AVec<'static, Option<blaze_ladder::body_ids::Pending>>,
        row_has_verify: AVec<'static, bool>,
        in_flight_verifies: usize,
        verify_window_start: Option<bstd::clock::Instant>,
        clock: &'h bstd::clock::Clock,
        compiled: &'h mut usize,
        cached: &'h mut usize,
        unkeyed: &'h mut usize,
        stubs: &'h mut usize,
        verify_ns: &'h mut u64,
        top_stats: Option<&'h mut CompileTopStats>,
        lto_lir_capture: Option<(ExportLtoMachine, [u8; 32], EmitMode)>,
        put_flusher: ExportPutFlusher,
        store_failed: bool,
        row_scratch: &'h mut Frame,
        frame: &'f Frame,
        heap: &'static blaze_own::Heap,
    }

    impl<D: blaze_core::Driver> ExportWalkHost<'_, '_, '_, '_, '_, '_, '_, '_, '_, '_, '_, '_, '_, D> {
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
        for ExportWalkHost<'_, '_, '_, '_, '_, '_, '_, '_, '_, '_, '_, '_, '_, D>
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
                clock: self.clock,
                prepared: false,
                uncached_verifies: 0,
                verify_ns: 0,
                last_verified_closed: None,
            };
            let lir_only_instance =
                kind == RowKind::Instance && matches!(self.lto_lir_capture, Some((_, _, EmitMode::LirOnly)));
            let lir_key_ctx = lir_key_ctx_for(self.walk, row, self.ids, self.lto_lir_capture);
            let step = step_row_serial_with_edges(
                self.walk,
                row,
                self.ids,
                self.codes,
                lir_only_instance,
                lir_key_ctx,
                self.builder,
                &mut verify_maker,
                &proof,
                &self.edge_recorder.prev,
                MOST_WALKED,
                self.scratch,
                &mut self.made_buf,
            );
            *self.verify_ns = self.verify_ns.saturating_add(verify_maker.verify_ns);
            let verified_closed = verify_maker.last_verified_closed;
            drop(verify_maker);
            match step {
                Ok((Stepped::Found(key), was_edge_hit, resolved_lir_key, _)) => {
                    *self.cached += 1;
                    if let Some(lk) = resolved_lir_key {
                        set_row_lir_key(self.row_lir_keys, row, lk);
                    }
                    let outcome = if was_edge_hit && lir_only_instance {
                        RowOutcome::LirStubKeyed(key)
                    } else if was_edge_hit {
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
                Ok((Stepped::Made(key), _, resolved_lir_key, _)) => {
                    *self.compiled += 1;
                    if let Some(hit_key) = self.unified.take_hit_program_bzir() {
                        self.dep_typed_program.push(hit_key);
                    }
                    if kind == RowKind::Instance
                        && let Some((ir_key, class)) = self.ids.lookup().dep_body_ir_key(tabled)
                    {
                        if snapshot_probe(self.snapshot, blaze_drive::Key(ir_key.0)).is_some() {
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
                    if let Some(lk) = resolved_lir_key {
                        set_row_lir_key(self.row_lir_keys, row, lk);
                    }
                    let staged_puts = if is_stub { 2usize } else { 1usize };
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
                Ok((Stepped::Unkeyed(_), _, _, captured_lir)) => {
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
                        self.outcomes.push(RowOutcome::LirStub { stub: copied, lir: captured_lir });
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
            while self.row_has_verify.len() < need_len {
                self.row_has_verify.push(false);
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
            let lir_only_instance =
                kind == RowKind::Instance && matches!(self.lto_lir_capture, Some((_, _, EmitMode::LirOnly)));
            let lir_key_ctx = lir_key_ctx_for(self.walk, row, self.ids, self.lto_lir_capture);
            let hits_before = self.walk.edge_cache_hits();
            let mut store = LirOnlyCodeStore::new(self.codes, lir_only_instance, lir_key_ctx);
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
            let resolved_lir_key = store.resolved_lir_key();
            drop(store);
            if let Some(lk) = resolved_lir_key {
                set_row_lir_key(self.row_lir_keys, row, lk);
            }
            match begun {
                Ok(Ok(stepped)) => {
                    let was_edge_hit = self.walk.edge_cache_hits() > hits_before;
                    match stepped {
                        Stepped::Found(key) => {
                            *self.cached += 1;
                            let outcome = if was_edge_hit && lir_only_instance {
                                RowOutcome::LirStubKeyed(key)
                            } else if was_edge_hit {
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
                                RowOutcome::LirStub { stub: copied, lir: None }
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
                    if verify_candidate.is_some() {
                        if let Some(flag) = self.row_has_verify.get_mut(rel) {
                            *flag = true;
                        }
                        if self.in_flight_verifies == 0 {
                            self.verify_window_start = Some(self.clock.now());
                        }
                        self.in_flight_verifies = self.in_flight_verifies.saturating_add(1);
                    }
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
            let had_verify = self.row_has_verify.get_mut(rel).is_some_and(|flag| core::mem::replace(flag, false));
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
                    let is_stub = entry_bytes.starts_with(LIR_STUB_MAGIC);
                    let is_closed = record_verified_any(
                        self.verified,
                        key,
                        under,
                        self.walk.tabled(row),
                        self.walk.name(row),
                        entry_bytes,
                        self.ids,
                    );
                    let mut noop_store = VerifiedHitNoopStore;
                    let finished = self
                        .walk
                        .finish::<RunError>(
                            pend,
                            entry_bytes,
                            self.ids,
                            &mut noop_store,
                            &body_ids::EntryForm,
                            MOST_WALKED,
                            self.scratch,
                        )
                        .map_err(|why| {
                            box_err(
                                ExportCliError::Walk {
                                    symbol: symbol.0,
                                    shown: owned_fmt(format_args!("{why}"), self.frame, self.heap.alloc()),
                                },
                                self.heap,
                            )
                        })?;
                    let found_key = match finished.stepped.key() {
                        Some(content) if content == under => under,
                        other => {
                            return Err(box_err(
                                ExportCliError::Walk {
                                    symbol: symbol.0,
                                    shown: owned_fmt(
                                        format_args!("verified hit content key mismatch: expected {:?}, got {other:?}", under),
                                        self.frame,
                                        self.heap.alloc(),
                                    ),
                                },
                                self.heap,
                            ));
                        }
                    };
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
                        *slot = Some(if is_stub {
                            RowOutcome::LirStubKeyed(found_key)
                        } else {
                            RowOutcome::Keyed(found_key)
                        });
                    }
                }
                Ok(crate::parallel_walk::NativeWorkerSuccess::Made(entry_bytes)) => {
                    let is_stub = entry_bytes.as_slice().starts_with(LIR_STUB_MAGIC);
                    let instance_key = pend.key();
                    let lir_only_instance =
                        kind == RowKind::Instance && matches!(self.lto_lir_capture, Some((_, _, EmitMode::LirOnly)));
                    let lir_key_ctx = lir_key_ctx_for(self.walk, row, self.ids, self.lto_lir_capture);
                    let (finish_res, resolved_lir_key) = {
                        let mut store = LirOnlyCodeStore::new(self.codes, lir_only_instance, lir_key_ctx);
                        if let Some(lir_slice) = done.lir_bytes.as_deref() {
                            store.stage_lir(done.built_lir_key, lir_slice);
                        }
                        let res = self.walk.finish::<RunError>(
                            pend,
                            entry_bytes.as_slice(),
                            self.ids,
                            &mut store,
                            &body_ids::EntryForm,
                            MOST_WALKED,
                            self.scratch,
                        );
                        (res, store.resolved_lir_key())
                    };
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
                            if let Some(lk) = resolved_lir_key {
                                set_row_lir_key(self.row_lir_keys, row, lk);
                            }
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
                            if let Some(lk) = resolved_lir_key {
                                set_row_lir_key(self.row_lir_keys, row, lk);
                            }
                            let staged_puts = if is_stub { 2usize } else { 1usize };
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
                                RowOutcome::LirStub { stub: copied, lir: done.lir_bytes }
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
            if had_verify {
                self.in_flight_verifies = self.in_flight_verifies.saturating_sub(1);
                if self.in_flight_verifies == 0
                    && let Some(started) = self.verify_window_start.take()
                {
                    let elapsed = self
                        .clock
                        .now()
                        .since(started)
                        .map_or(0, |d| u64::try_from(d.as_nanos()).unwrap_or(u64::MAX));
                    *self.verify_ns = self.verify_ns.saturating_add(elapsed);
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

        fn poll_coordinator(&mut self, cx: &Cx) {
            self.factory.poll_procs(cx, self.procs);
        }
    }

    let mut host = ExportWalkHost {
        start_row,
        root_count,
        used_parallel: false,
        factory: &factory,
        procs,
        snapshot: crates.snapshot(),
        dep_bzir_pool,
        shared_front,
        list,
        ids,
        builder,
        walk,
        lent,
        codes,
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
        row_has_verify: Vec::new_in(heap.alloc()),
        in_flight_verifies: 0,
        verify_window_start: None,
        clock,
        compiled,
        cached,
        unkeyed,
        stubs,
        verify_ns,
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
    if let Some(started) = host.verify_window_start.take() {
        let elapsed = clock
            .now()
            .since(started)
            .map_or(0, |d| u64::try_from(d.as_nanos()).unwrap_or(u64::MAX));
        *host.verify_ns = host.verify_ns.saturating_add(elapsed);
    }
    match walk_res {
        Ok(()) => {
            host.flush_staged_puts()?;
        }
        Err(walk_err) => {
            if !host.store_failed {
                if let Err(flush_err) = host.flush_staged_puts() {
                    bstd::error::ignored(flush_err, Ignore::AfterFailure);
                }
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

/// Accumulated row counts produced during the reachability walk phases of `export_program`.
#[derive(Default)]
pub(super) struct ExportWalkCounts {
    pub(super) compiled: usize,
    pub(super) cached: usize,
    pub(super) unkeyed: usize,
    pub(super) stubs: usize,
    pub(super) verify_ns: u64,
}

/// Read-only command and walk inputs for [`run_export_walk_phase`], statically requiring
/// [`crate::run_ids::ReadableRunIds`] (Rule 74).
pub(super) struct WalkInputs<'r, 'f, 'p, 'n, 's> {
    pub(super) cx: &'r Cx,
    pub(super) clock: &'r bstd::clock::Clock,
    pub(super) root: &'r bstd::fs::Dir<bstd::fs::ReadWrite>,
    pub(super) crates: run_names::RunCrates<'n>,
    pub(super) sync_typed_export: crate::engine_body_record::SyncTypedFrom<'r>,
    pub(super) dep_bzir_pool: &'r DepBodyIrPool,
    pub(super) shared_front: &'r SharedLazyFrontHandle,
    pub(super) impl_shelf: Option<&'r dyn blaze_ladder::front2::buckets::ShelfSource>,
    pub(super) maker_procs: &'r dyn crate::job_texts::ProcsByNeed<'p>,
    pub(super) list: &'r blaze_world::crate_list::CrateList<'r>,
    pub(super) ids: &'r crate::run_ids::ReadableRunIds<'s>,
    pub(super) builder: &'r blaze_ladder::code_records::Builder,
    pub(super) maker_entry: Option<ItemKey>,
    pub(super) maker_start: blaze_ladder::run::special::MakerStart,
    pub(super) export_workers: usize,
    pub(super) root_count: usize,
    pub(super) build_shape: blaze_ids::ContentId,
    pub(super) today: &'r crate::start_list::Today,
    pub(super) closed_crates_digest: [u8; 32],
    pub(super) export_verified_id: blaze_ids::ContentId,
    pub(super) lto_producer_digest: [u8; 32],
    pub(super) walk_lto_capture: Option<(ExportLtoMachine, [u8; 32], EmitMode)>,
    pub(super) phases: &'r Phases,
    pub(super) watch: &'r dyn blaze_screen::Watch,
    pub(super) bin_label: &'r str,
    pub(super) frame: &'f Frame,
    pub(super) heap: &'static blaze_own::Heap,
}

/// Mutable walk tables and store handles threaded through [`run_export_walk_phase`].
pub(super) struct WalkState<'a, 'm, 'n, 'uh, 'ut, D: blaze_core::Driver> {
    pub(super) walk: Walk<'a>,
    pub(super) next_row: usize,
    pub(super) lent: &'m blaze_cas::plain::Lent<D, crate::store::plain_place::StoreAlloc>,
    pub(super) codes: HomeCodeStore<'m, D>,
    pub(super) row_lir_keys: Vec<Option<[u8; 32]>, SharedAlloc<'static>>,
    pub(super) pending_typed_batches: Vec<crate::engine_body_record::WorkerTypedBatch, SharedAlloc<'static>>,
    pub(super) pending_body_ir_puts: Vec<crate::parallel_walk::NativeDepBodyIr, SharedAlloc<'static>>,
    pub(super) dep_typed_program: AVec<'a, blaze_cas::Key>,
    pub(super) dep_typed_toolchain: AVec<'a, blaze_cas::Key>,
    pub(super) maker: Maker<'n, crate::run_ids::Runnable, SharedTyping<crate::engine_body_record::StoreTyped<'n>>>,
    pub(super) unified: ExportUnifiedState<'uh, 'ut, 'n>,
    pub(super) verified: crate::test_cache::VerifiedCache,
    pub(super) edge_recorder: WalkEdgeRecorder<'a>,
    pub(super) scratch: Scratch<'a>,
    pub(super) outcomes: AVec<'a, RowOutcome>,
    pub(super) counts: ExportWalkCounts,
    pub(super) top_stats: Option<CompileTopStats>,
    pub(super) row_scratch: Frame,
}

/// Phase 1 of `export_program`: runs the initial serial-to-parallel whole-program reachability
/// walk, flushes buffered dep/toolchain `Typed` and `BZIR01` records, and persists the walk's
/// verified cache, `BLZCEG01` call-graph edges, and closing roots checkpoint before LTO runs.
#[inline(never)]
pub(super) fn run_export_walk_phase<D: blaze_core::Driver>(
    inputs: &WalkInputs<'_, '_, '_, '_, '_>,
    state: &mut WalkState<'_, '_, '_, '_, '_, D>,
) -> Result<u64, CliError> {
    let ids: &crate::run_ids::RunIds<'_> = &**inputs.ids;
    let mut serial_made_buf: AVec<'_, u8> = Vec::new_in(inputs.heap.alloc());
    let walk_began = inputs.phases.now();
    let mut uncached_verifies = 0usize;
    report_build_activity(inputs.watch, "compiling", inputs.bin_label, Some((0, state.walk.len())), 1, "lowering", 0);
    {
        let _walk_span = inputs.cx.span("export: walk reachable functions");
        while state.next_row < state.walk.len() {
            if inputs.export_workers >= 1 && state.counts.compiled.saturating_add(uncached_verifies) >= EXPORT_PAR_MIN_MISSES {
                walk_remaining_parallel(
                    inputs.cx,
                    inputs.clock,
                    inputs.root,
                    inputs.crates,
                    inputs.sync_typed_export,
                    inputs.dep_bzir_pool,
                    inputs.shared_front,
                    inputs.impl_shelf,
                    inputs.maker_procs,
                    inputs.list,
                    ids,
                    inputs.builder,
                    inputs.maker_entry,
                    inputs.maker_start,
                    inputs.export_workers,
                    inputs.root_count,
                    &mut state.walk,
                    &mut state.next_row,
                    state.lent,
                    &mut state.codes,
                    &mut state.row_lir_keys,
                    &mut state.pending_typed_batches,
                    &mut state.pending_body_ir_puts,
                    &mut state.dep_typed_program,
                    &mut state.dep_typed_toolchain,
                    &mut state.maker,
                    &mut state.unified,
                    &mut state.verified,
                    &mut state.edge_recorder,
                    &mut state.scratch,
                    &mut state.outcomes,
                    &mut state.counts.compiled,
                    &mut state.counts.cached,
                    &mut state.counts.unkeyed,
                    &mut state.counts.stubs,
                    &mut state.counts.verify_ns,
                    state.top_stats.as_mut(),
                    inputs.walk_lto_capture,
                    inputs.watch,
                    inputs.bin_label,
                    &mut state.row_scratch,
                    inputs.frame,
                    inputs.heap,
                )?;
                break;
            }
            if state.next_row == 0 || state.next_row.is_multiple_of(16) {
                let elapsed_ms = inputs.phases.since(walk_began) / 1_000_000;
                report_build_activity(
                    inputs.watch,
                    "compiling",
                    inputs.bin_label,
                    Some((state.next_row, state.walk.len())),
                    1,
                    "lowering",
                    elapsed_ms,
                );
            }
            let row = state.next_row;
            state.next_row += 1;
            let tabled = state.walk.tabled(row);
            let symbol = state.walk.symbol(row);
            let kind = state.walk.kind(row);
            let proof = ids.runnable(tabled).map_err(|why| {
                let krate = crate_of_item(inputs.list, tabled, inputs.heap.alloc());
                box_err(
                    ExportCliError::NotChecked {
                        krate,
                        function: tabled,
                        symbol: symbol.0,
                        row,
                        reached: state.walk.len(),
                        compiled: state.counts.compiled,
                        cached: state.counts.cached,
                        why,
                    },
                    inputs.heap,
                )
            })?;
            let enclosers = crate::test_drive::suite_cache::local_enclosers_of(&state.walk, row, tabled);
            let mut verify_maker = LazyVerifyMaker {
                maker: &mut state.maker,
                shared: inputs.shared_front,
                enclosers: &enclosers,
                ids,
                verified: &mut state.verified,
                unified: Some(&mut state.unified),
                clock: inputs.clock,
                prepared: false,
                uncached_verifies: 0,
                verify_ns: 0,
                last_verified_closed: None,
            };
            let lir_only_instance =
                kind == RowKind::Instance && matches!(inputs.walk_lto_capture, Some((_, _, EmitMode::LirOnly)));
            let lir_key_ctx = lir_key_ctx_for(&state.walk, row, ids, inputs.walk_lto_capture);
            let step = step_row_serial_with_edges(
                &mut state.walk,
                row,
                ids,
                &mut state.codes,
                lir_only_instance,
                lir_key_ctx,
                inputs.builder,
                &mut verify_maker,
                &proof,
                &state.edge_recorder.prev,
                MOST_WALKED,
                &mut state.scratch,
                &mut serial_made_buf,
            );
            uncached_verifies = uncached_verifies.saturating_add(verify_maker.uncached_verifies);
            state.counts.verify_ns = state.counts.verify_ns.saturating_add(verify_maker.verify_ns);
            let verified_closed = verify_maker.last_verified_closed;
            drop(verify_maker);
            match step {
                Ok((Stepped::Found(key), was_edge_hit, resolved_lir_key, _)) => {
                    state.counts.cached += 1;
                    if let Some(lk) = resolved_lir_key {
                        set_row_lir_key(&mut state.row_lir_keys, row, lk);
                    }
                    let outcome = if was_edge_hit && lir_only_instance {
                        RowOutcome::LirStubKeyed(key)
                    } else if was_edge_hit {
                        RowOutcome::Keyed(key)
                    } else {
                        found_outcome(&state.codes, key)
                    };
                    state.edge_recorder.record_row(
                        &state.walk,
                        row,
                        key,
                        was_edge_hit,
                        verified_closed,
                        ids,
                        &mut state.row_scratch,
                        inputs.frame,
                        inputs.heap,
                    )?;
                    state.outcomes.push(outcome);
                }
                Ok((Stepped::Made(key), _, resolved_lir_key, _)) => {
                    state.counts.compiled += 1;
                    if let Some(hit_key) = state.unified.take_hit_program_bzir() {
                        state.dep_typed_program.push(hit_key);
                    }
                    if kind == RowKind::Instance
                        && let Some((ir_key, class)) = ids.lookup().dep_body_ir_key(tabled)
                    {
                        if snapshot_probe(inputs.crates.snapshot(), blaze_drive::Key(ir_key.0)).is_some() {
                            if matches!(class, blaze_ladder::code_records::CodeClass::Program) {
                                state.dep_typed_program.push(ir_key);
                            }
                        } else if inputs.dep_bzir_pool.try_claim(tabled)
                            && let Some(bytes) = state.maker.encode_bzir01_in(tabled, inputs.heap.shared())
                        {
                            inputs.dep_bzir_pool.insert_bytes(tabled, bytes.as_slice());
                            state.pending_body_ir_puts.push(crate::parallel_walk::NativeDepBodyIr {
                                key: ir_key,
                                class,
                                bytes,
                            });
                        }
                    }
                    let made_bytes = serial_made_buf.as_slice();
                    let is_stub = made_bytes.starts_with(LIR_STUB_MAGIC);
                    let is_closed = record_verified_made(
                        &mut state.verified,
                        symbol,
                        tabled,
                        state.walk.name(row),
                        made_bytes,
                        key,
                        ids,
                        inputs.builder,
                        &mut state.row_scratch,
                    );
                    state.edge_recorder.record_row(
                        &state.walk,
                        row,
                        key,
                        false,
                        is_closed,
                        ids,
                        &mut state.row_scratch,
                        inputs.frame,
                        inputs.heap,
                    )?;
                    if let Some(lk) = resolved_lir_key {
                        set_row_lir_key(&mut state.row_lir_keys, row, lk);
                    }
                    if let Some(top) = state.top_stats.as_mut()
                        && let Some(sizes) = state.maker.take_last_make()
                    {
                        top.record_sizes(&sizes);
                    }
                    if is_stub {
                        state.outcomes.push(RowOutcome::LirStubKeyed(key));
                    } else {
                        state.outcomes.push(RowOutcome::Keyed(key));
                    }
                }
                Ok((Stepped::Unkeyed(_), _, _, captured_lir)) => {
                    state.counts.unkeyed += 1;
                    if let Some(top) = state.top_stats.as_mut()
                        && let Some(sizes) = state.maker.take_last_make()
                    {
                        top.record_sizes(&sizes);
                    }
                    let made_bytes = serial_made_buf.as_slice();
                    let is_stub = made_bytes.starts_with(LIR_STUB_MAGIC);
                    let mut copied: Vec<u8, SharedAlloc<'static>> = Vec::with_capacity_in(made_bytes.len(), inputs.heap.shared());
                    copied.extend_from_slice(made_bytes);
                    if is_stub {
                        state.outcomes.push(RowOutcome::LirStub { stub: copied, lir: captured_lir });
                    } else {
                        state.outcomes.push(RowOutcome::Unkeyed(copied));
                    }
                }
                Err(why) if row >= inputs.root_count && kind == RowKind::Instance && why.scope() == blaze_ladder::scope::Scope::One => {
                    let stub_bytes = make_unbuilt_stub_record(
                        symbol,
                        format_args!("blaze build: called unbuilt function: {why}"),
                        &mut state.row_scratch,
                        inputs.heap,
                    )
                    .map_err(|e| box_err(e, inputs.heap))?;
                    state.counts.stubs += 1;
                    state.outcomes.push(RowOutcome::UnbuiltStub(stub_bytes));
                }
                Err(why) => {
                    return Err(box_err(
                        ExportCliError::Walk {
                            symbol: symbol.0,
                            shown: owned_fmt(format_args!("{why}"), inputs.frame, inputs.heap.alloc()),
                        },
                        inputs.heap,
                    ));
                }
            }
        }
    }
    let walk_ns = inputs.phases.since(walk_began);
    drop(serial_made_buf);

    // Flush deduplicated dep/toolchain `Typed` and `BZIR01` records buffered during the parallel
    // walk in one post-walk batch before committing roots.
    flush_worker_typed_batches(
        state.lent,
        &mut state.pending_typed_batches,
        &mut state.dep_typed_program,
        &mut state.dep_typed_toolchain,
        inputs.frame,
        inputs.heap,
    )?;
    flush_dep_body_ir_puts(
        state.lent,
        &mut state.pending_body_ir_puts,
        &mut state.dep_typed_program,
        &mut state.dep_typed_toolchain,
        inputs.frame,
        inputs.heap,
    )?;

    // Commit and root all compiled `CodeRecord`s, persisted `BLZCEG01` walk edge caches, and
    // dep/toolchain `Typed` batches BEFORE LTO or `blaze_export::export()` runs, so a
    // downstream LTO/linker/output failure never discards compiled work, and unlent store arena
    // chunks are freed before linking.
    state
        .verified
        .save_split(
            state.lent,
            inputs.export_verified_id,
            *inputs.today.certificate.bytes(),
            inputs.closed_crates_digest,
            inputs.heap.alloc(),
        )
        .map_err(|why| box_err(ExportCliError::VerifiedCache { at: "save", why }, inputs.heap))?;
    state.edge_recorder.save_into(
        state.lent,
        inputs.build_shape,
        *inputs.today.certificate.bytes(),
        inputs.closed_crates_digest,
        inputs.lto_producer_digest,
        &mut state.dep_typed_program,
        inputs.frame,
        inputs.heap,
    )?;
    checkpoint_export_roots(
        state.lent,
        inputs.today,
        inputs.builder.toolchain,
        &mut state.codes,
        &state.maker.typing().kept,
        state.dep_typed_program.as_slice(),
        state.dep_typed_toolchain.as_slice(),
        &[],
        inputs.heap,
    )?;
    Ok(walk_ns)
}

/// Seeds a fresh [`Walk`] with all entry/export roots in deterministic LPT order (largest generic
/// instance name first, tie-broken ascending by `(tabled, name)`, Rule 25) plus all Rust
/// `.init_array` / `__mod_init_func` initializer statics.
#[inline(never)]
pub(super) fn seed_export_walk_roots(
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
