//! Parallel executable linking, Mach-O delta patch-linking, and atomic output publishing for
//! `blaze build`.

use core::fmt;

use blaze_code::record::Symbol as CodeSymbol;
use blaze_export::{
    DeltaRefusal, DeltaResult, ExportLinkTimes, ExportRunner, Exported, Platform, RecordView,
    RecordsProgramIn, SequentialExportRunner, SlotTable, SlotTableCodecError,
};
use blaze_own::{AString, AVec, SharedAlloc, String, Vec};
use bstd::Cx;
use bstd::fs::{Content, Durable, Fs, FsKind};
use bstd::mem::Frame;
use bstd::path::Path;

use crate::CliError;
use crate::phases::Phases;

use super::error::{ExportCliError, OutputPathIssue, box_err, owned_fmt, owned_str};
use super::report_build_activity;

/// Virtual reservation for the short-lived Mach-O delta read frame holding the previous executable
/// and `.blaze-slots` sidecar only during `try_macho_delta_link` (dropped immediately upon return
/// so a fallback full link never holds duplicate image bytes in RAM; untouched pages cost zero RSS).
pub(super) const DELTA_READ_FRAME_RESERVE: usize = 5 << 30;

/// Sidecar file suffix persisted next to a Mach-O executable for incremental delta patch-linking.
pub(super) const SLOTS_SIDECAR_SUFFIX: &str = ".blaze-slots";

/// Upper bound on changed functions eligible for in-place Mach-O delta patch-linking before
/// falling cleanly into a full BOLT-reordered link.
pub(super) const MACHO_DELTA_MAX_CHANGED_FNS: usize = 256;

/// Explicit reason why a macOS arm64 `--release` / `--standalone` build ran a full Mach-O link
/// instead of an in-place delta patch (Rule 3).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum DeltaSkipNote {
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
pub(super) enum DeltaLinkReport {
    NotApplicable,
    Patched { patched_fns: usize, total_fns: usize, touched_pages: usize },
    FullLink { reason: DeltaSkipNote },
}

/// Lock-free live progress reporter shared across parallel `blaze_export::export_par` link workers.
pub(super) struct LinkProgress<'c> {
    watch: &'c (dyn blaze_screen::Watch + Sync),
    clock: &'c bstd::clock::Clock,
    started: bstd::clock::Instant,
    platform_hint: &'static str,
    phase_idx: core::sync::atomic::AtomicUsize,
    last_emit_ms: core::sync::atomic::AtomicU64,
}

impl<'c> LinkProgress<'c> {
    pub(super) fn new(
        watch: &'c (dyn blaze_screen::Watch + Sync),
        clock: &'c bstd::clock::Clock,
        started: bstd::clock::Instant,
        platform: Platform,
    ) -> Self {
        let platform_hint = match platform {
            Platform::MacosArm64 => "mach-o",
            Platform::LinuxArm64 | Platform::LinuxX86_64 => "elf",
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

    pub(super) fn next_phase_label(&self) -> &'static str {
        match self.phase_idx.fetch_add(1, core::sync::atomic::Ordering::Relaxed) {
            0 => "folding",
            1 => "relocs",
            2 => "text",
            _ => "codesign",
        }
    }

    pub(super) fn maybe_emit(&self, label: &'static str, done: usize, total: usize, active: usize, force: bool) {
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
pub(super) struct CliExportRunner<'c> {
    pub(super) cx: &'c Cx,
    pub(super) workers: core::num::NonZeroU32,
    pub(super) shared: SharedAlloc<'static>,
    pub(super) phases: &'c Phases,
    pub(super) began: bstd::clock::Instant,
    pub(super) progress: Option<LinkProgress<'c>>,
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

/// Linked native executable bytes, optional `.blaze-slots` sidecar bytes, and telemetry from
/// [`link_export_program`].
pub(super) struct LinkedExport {
    pub(super) exe_bytes: AVec<'static, u8>,
    pub(super) slot_path: Option<AString<'static>>,
    pub(super) next_slot_table_bytes: Option<AVec<'static, u8>>,
    pub(super) skip_exe_write: bool,
    pub(super) exported: Exported,
    pub(super) link_times: ExportLinkTimes,
    pub(super) delta_report: DeltaLinkReport,
}

/// Phase 4 of `export_program`: links `program_in` for `platform` (attempting `O(|changed|)`
/// Mach-O delta patch-linking on macOS arm64 before full parallel linking) and encodes any
/// updated `BLZSLT01` slot table sidecar.
#[inline(never)]
#[expect(clippy::too_many_arguments, reason = "link phase joins platform, fs, output path, ProgramIn, worker budget, progress, and allocators")]
pub(super) fn link_export_program(
    cx: &Cx,
    fs: &Fs,
    workers: core::num::NonZeroU32,
    clock: &bstd::clock::Clock,
    platform: Platform,
    output_path: &str,
    program_in: &RecordsProgramIn<'_>,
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
                let _link_span = cx.span("export: blaze_export::export_records_par");
                let (exported, link_times, maybe_slots) = blaze_export::export_records_par_with_slots(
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
        let _link_span = cx.span("export: blaze_export::export_records_par");
        let (exported, link_times) =
            blaze_export::export_records_par(program_in, platform, &mut exe_bytes, heap.alloc(), &export_runner)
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

/// `Send`-safe typed error for overlapped export file read/write worker tasks (Rule 3, Rule 20),
/// converting losslessly into the exact [`CliError`] / [`ExportCliError`] variants on join.
#[derive(Debug)]
pub(super) enum OutputIoWorkerError {
    BadOutputPath { path: String<SharedAlloc<'static>>, why: OutputPathIssue },
    OutputPath(bstd::path::PathError),
    OutputHome(bstd::fs::HomeError),
    WriteOutput(bstd::fs::FsError),
    ReadOutput(bstd::fs::FsError),
    #[cfg(unix)]
    Chmod { path: String<SharedAlloc<'static>>, errno: blaze_sys::Errno },
    #[cfg(unix)]
    PreallocWrite {
        path: String<SharedAlloc<'static>>,
        what: &'static str,
        errno: blaze_sys::Errno,
    },
    Frame,
    TaskStopped(&'static str),
}

impl OutputIoWorkerError {
    pub(super) fn into_cli_error(self, heap: &'static blaze_own::Heap) -> CliError {
        let err = match self {
            OutputIoWorkerError::BadOutputPath { path, why } => ExportCliError::BadOutputPath {
                path: owned_str(path.as_str(), heap.alloc()),
                why,
            },
            OutputIoWorkerError::OutputPath(e) => ExportCliError::OutputPath(e),
            OutputIoWorkerError::OutputHome(e) => ExportCliError::OutputHome(e),
            OutputIoWorkerError::WriteOutput(e) => ExportCliError::WriteOutput(e),
            OutputIoWorkerError::ReadOutput(e) => ExportCliError::ReadOutput(e),
            #[cfg(unix)]
            OutputIoWorkerError::Chmod { path, errno } => ExportCliError::Chmod {
                path: owned_str(path.as_str(), heap.alloc()),
                errno,
            },
            #[cfg(unix)]
            OutputIoWorkerError::PreallocWrite { path, what, errno } => {
                use blaze_text::Writes as _;
                let mut shown = String::new_in(heap.alloc());
                shown.str("`").str(path.as_str()).str("`: ").str(errno.name()).str(" (").int(errno.raw()).str("): ").str(errno.what());
                ExportCliError::Decode { symbol: [0; 32], what, shown }
            }
            OutputIoWorkerError::Frame => ExportCliError::Frame,
            OutputIoWorkerError::TaskStopped(what) => ExportCliError::Decode {
                symbol: [0; 32],
                what,
                shown: owned_str("export I/O worker task stopped", heap.alloc()),
            },
        };
        box_err(err, heap)
    }
}

fn ensure_output_parent_dir_send(
    cx: &Cx,
    fs: &Fs,
    target: OutputTarget<'_>,
    shared: SharedAlloc<'static>,
) -> Result<(), OutputIoWorkerError> {
    match target {
        OutputTarget::Relative(rel) => {
            if let Some((parent, _)) = rel.rsplit_once('/') {
                let mut cur = String::with_capacity_in(parent.len(), shared);
                for comp in parent.split('/') {
                    if comp.is_empty() || comp == "." {
                        continue;
                    }
                    if !cur.is_empty() {
                        cur.push('/');
                    }
                    cur.push_str(comp);
                    let p = Path::new(cur.as_str()).map_err(OutputIoWorkerError::OutputPath)?;
                    match fs.root().make_dir(cx, &p, Durable::No) {
                        Ok(_) => {}
                        Err(err) if err.kind == FsKind::Exists => {}
                        Err(err) => return Err(OutputIoWorkerError::WriteOutput(err)),
                    }
                }
            }
        }
        OutputTarget::Absolute { parent, dir, .. } => {
            let dir_path = Path::new(dir).map_err(OutputIoWorkerError::OutputPath)?;
            let _ = fs.home(cx, parent, &dir_path).map_err(OutputIoWorkerError::OutputHome)?;
        }
    }
    Ok(())
}

fn write_output_file_send(
    cx: &Cx,
    fs: &Fs,
    output_path: &str,
    bytes: &[u8],
    executable: bool,
    shared: SharedAlloc<'static>,
) -> Result<(), OutputIoWorkerError> {
    let target = parse_output_target(output_path).map_err(|why| OutputIoWorkerError::BadOutputPath {
        path: String::from_str_in(output_path, shared),
        why,
    })?;
    #[cfg(unix)]
    if executable && !cx.is_simulated() {
        ensure_output_parent_dir_send(cx, fs, target, shared)?;
        return write_preallocated_file_unix(output_path, bytes, true, shared);
    }
    match target {
        OutputTarget::Relative(rel) => {
            let path = Path::new(rel).map_err(OutputIoWorkerError::OutputPath)?;
            fs.root()
                .publish(cx, &path, Content::bytes(bytes), Durable::No)
                .map_err(OutputIoWorkerError::WriteOutput)?;
        }
        OutputTarget::Absolute { parent, dir, file } => {
            let dir_path = Path::new(dir).map_err(OutputIoWorkerError::OutputPath)?;
            let file_path = Path::new(file).map_err(OutputIoWorkerError::OutputPath)?;
            let out_dir = fs.home(cx, parent, &dir_path).map_err(OutputIoWorkerError::OutputHome)?;
            out_dir
                .publish(cx, &file_path, Content::bytes(bytes), Durable::No)
                .map_err(OutputIoWorkerError::WriteOutput)?;
        }
    }
    Ok(())
}

fn read_existing_output_shared(
    cx: &Cx,
    fs: &Fs,
    path_str: &str,
    label: &'static str,
    frame_reserve: Option<usize>,
    shared: SharedAlloc<'static>,
) -> Result<Option<Vec<u8, SharedAlloc<'static>>>, OutputIoWorkerError> {
    let target = parse_output_target(path_str).map_err(|why| OutputIoWorkerError::BadOutputPath {
        path: String::from_str_in(path_str, shared),
        why,
    })?;
    let local_frame = match frame_reserve {
        Some(reserve) => Some(Frame::with_reserve(reserve, bstd::mem::Tag::Other).map_err(|_| OutputIoWorkerError::Frame)?),
        None => None,
    };
    let read_frame: &Frame = local_frame.as_ref().unwrap_or_else(|| cx.frame());
    let mut bytes = bstd::mem::Bytes::new_in(read_frame, label);
    let read_res = match target {
        OutputTarget::Relative(rel) => {
            let path = Path::new(rel).map_err(OutputIoWorkerError::OutputPath)?;
            fs.root().read_all(cx, &path, &mut bytes)
        }
        OutputTarget::Absolute { parent, dir, file } => {
            let dir_path = Path::new(dir).map_err(OutputIoWorkerError::OutputPath)?;
            let file_path = Path::new(file).map_err(OutputIoWorkerError::OutputPath)?;
            let out_dir = fs.home(cx, parent, &dir_path).map_err(OutputIoWorkerError::OutputHome)?;
            out_dir.read_all(cx, &file_path, &mut bytes)
        }
    };
    match read_res {
        Ok(_) => {
            let mut out = Vec::with_capacity_in(bytes.len(), shared);
            out.extend_from_slice(bytes.as_slice());
            Ok(Some(out))
        }
        Err(err) if err.kind == FsKind::NotFound => Ok(None),
        Err(err) => Err(OutputIoWorkerError::ReadOutput(err)),
    }
}

/// `Send`-safe entry point for [`write_export_outputs`] taking pure `&str` / `&[u8]` slices so
/// callers can overlap it with disjoint store commits (`Max`, never `Sum`, Rule 100).
#[inline(never)]
pub(super) fn write_export_outputs_slices_send(
    cx: &Cx,
    fs: &Fs,
    output_path: &str,
    exe_bytes: Option<&[u8]>,
    slot_pair: Option<(&str, &[u8])>,
    phases: &Phases,
    shared: SharedAlloc<'static>,
) -> Result<u64, OutputIoWorkerError> {
    let io_began = phases.now();
    match (exe_bytes, slot_pair) {
        (Some(exe_slice), Some((slot_path_str, slot_bytes_slice))) if cx.workers() > 1 => {
            let scope = cx.scope();
            let slot_handle = scope.may_overlap(
                "export: write BLZSLT01 sidecar",
                1 << 20,
                move |wcx: &Cx| -> Result<Result<(), OutputIoWorkerError>, core::convert::Infallible> {
                    Ok(write_output_file_send(wcx, fs, slot_path_str, slot_bytes_slice, false, shared))
                },
            );
            let exe_res = write_output_file_send(cx, fs, output_path, exe_slice, true, shared);
            let slot_res = match slot_handle.join(cx) {
                Ok(res) => res,
                Err(_) => Err(OutputIoWorkerError::TaskStopped("BLZSLT01 sidecar write")),
            };
            let _ = scope.join(cx);
            exe_res?;
            slot_res?;
        }
        (Some(exe_slice), Some((slot_path_str, slot_bytes_slice))) => {
            write_output_file_send(cx, fs, output_path, exe_slice, true, shared)?;
            write_output_file_send(cx, fs, slot_path_str, slot_bytes_slice, false, shared)?;
        }
        (Some(exe_slice), None) => {
            write_output_file_send(cx, fs, output_path, exe_slice, true, shared)?;
        }
        (None, Some((slot_path_str, slot_bytes_slice))) => {
            write_output_file_send(cx, fs, slot_path_str, slot_bytes_slice, false, shared)?;
        }
        (None, None) => {}
    }
    Ok(phases.since(io_began))
}

/// Atomically publishes the linked executable (when modified) and optional `.blaze-slots` sidecar,
/// overlapping both independent file writes when multiple workers are available (`Max`, never
/// `Sum`, Rule 100), and returning total I/O duration in nanoseconds.
#[inline(never)]
pub(super) fn write_export_outputs(
    cx: &Cx,
    fs: &Fs,
    output_path: &str,
    linked: &LinkedExport,
    phases: &Phases,
    heap: &'static blaze_own::Heap,
) -> Result<u64, CliError> {
    let exe_bytes = (!linked.skip_exe_write).then_some(linked.exe_bytes.as_slice());
    let slot_pair = linked
        .slot_path
        .as_deref()
        .zip(linked.next_slot_table_bytes.as_deref());
    write_export_outputs_slices_send(cx, fs, output_path, exe_bytes, slot_pair, phases, heap.shared())
        .map_err(|err| err.into_cli_error(heap))
}

/// Splits an explicit or default output path into either a relative path beneath `fs.root()`
/// or an absolute `(parent_root, subdir_name, file_name)` triple for `fs.home(...)`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum OutputTarget<'a> {
    Relative(&'a str),
    Absolute { parent: &'a str, dir: &'a str, file: &'a str },
}

pub(super) fn parse_output_target(raw: &str) -> Result<OutputTarget<'_>, OutputPathIssue> {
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
pub(super) fn ensure_output_parent_dir(cx: &Cx, fs: &Fs, output_path: &str, heap: &'static blaze_own::Heap) -> Result<(), CliError> {
    let target = parse_output_target(output_path).map_err(|why| {
        box_err(ExportCliError::BadOutputPath { path: owned_str(output_path, heap.alloc()), why }, heap)
    })?;
    ensure_output_parent_dir_send(cx, fs, target, heap.shared())
        .map_err(|err| err.into_cli_error(heap))
}

/// Atomically publishes `bytes` to `output_path` (preallocating blocks via `F_PREALLOCATE` /
/// `fallocate` for executables on real Unix hosts, and through `bstd::fs` otherwise), optionally
/// marking the file executable (`0o755`).
pub(super) fn write_output_file(cx: &Cx, fs: &Fs, output_path: &str, bytes: &[u8], executable: bool, heap: &'static blaze_own::Heap) -> Result<(), CliError> {
    write_output_file_send(cx, fs, output_path, bytes, executable, heap.shared())
        .map_err(|err| err.into_cli_error(heap))
}

/// Atomically publishes `bytes` to `output_path` through `bstd::fs` and marks the resulting file
/// executable (`0o755`) on real Unix hosts.
pub(super) fn write_executable(cx: &Cx, fs: &Fs, output_path: &str, bytes: &[u8], heap: &'static blaze_own::Heap) -> Result<(), CliError> {
    write_output_file(cx, fs, output_path, bytes, true, heap)
}

/// Reads an existing output file (executable or `.blaze-slots` sidecar) through `bstd::fs` into
/// `frame`. Returns `Ok(None)` ONLY when the file does not exist (`FsKind::NotFound`); invalid
/// paths, home errors, and real filesystem I/O errors are returned as typed [`CliError`]s
/// (Rule 3: never silently swallow I/O failures).
pub(super) fn read_existing_output_file<'f>(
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

pub(super) enum MachoDeltaAttempt<'a> {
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

/// Pure sans-IO scan identifying every user function whose canonical `bzcode10` record digest
/// changed relative to `prev_slots` (Rule 14, Rule 25).
fn scan_delta_changed_functions<'p>(
    functions: &[blaze_export::RecordFunction<'p>],
    prev_slots: &SlotTable<'_>,
    shared: SharedAlloc<'static>,
) -> Result<Vec<(CodeSymbol, RecordView<'p>), SharedAlloc<'static>>, DeltaSkipNote> {
    let mut seen_slots: Vec<bool, SharedAlloc<'static>> = Vec::from_elem_in(false, prev_slots.slots().len(), shared);
    let mut changed: Vec<(CodeSymbol, RecordView<'p>), SharedAlloc<'static>> = Vec::new_in(shared);
    for f in functions {
        let Some(slot_idx) = prev_slots.slot_index(f.symbol) else {
            return Err(DeltaSkipNote::FunctionSetChanged);
        };
        let Some(meta) = prev_slots.slot_meta(slot_idx) else {
            return Err(DeltaSkipNote::MissingSlotMeta);
        };
        if !meta.is_user_fn {
            return Err(DeltaSkipNote::FunctionSetChanged);
        }
        let Some(seen) = seen_slots.get_mut(slot_idx) else {
            return Err(DeltaSkipNote::FunctionSetChanged);
        };
        if *seen {
            return Err(DeltaSkipNote::FunctionSetChanged);
        }
        *seen = true;
        if blaze_export::raw_record_digest(f.record.bytes()) != meta.record_digest {
            changed.push((f.symbol, f.record));
        }
    }
    Ok(changed)
}

/// Attempts an `O(|changed|)` incremental Mach-O delta patch-link against the previous executable
/// at `output_path` and its persisted `BLZSLT01` sidecar at `slot_path` (Rules 3, 21, 25, 100).
///
/// Pipelined two-stage overlap (`Max`, never `Sum`):
/// 1. Overlaps reading `slot_path` on a worker with computing `records_delta_inputs_digest` on
///    the coordinator, and bails out before reading `output_path` whenever the sidecar is
///    absent/invalid or non-text inputs/function count changed (avoiding a wasted 10–100 MB disk
///    read).
/// 2. Overlaps reading `output_path` into a short-lived local frame with scanning per-function
///    record digests across `program_in.functions` on a worker.
#[expect(clippy::too_many_arguments, reason = "delta link coordinator joins fs, output paths, ProgramIn, error frame, heap, and runner")]
pub(super) fn try_macho_delta_link<R: ExportRunner>(
    cx: &Cx,
    fs: &Fs,
    output_path: &str,
    slot_path: &str,
    program_in: &RecordsProgramIn<'_>,
    err_frame: &Frame,
    heap: &'static blaze_own::Heap,
    runner: &R,
) -> Result<MachoDeltaAttempt<'static>, CliError> {
    let _delta_span = cx.span("export: macho_delta_link");
    let alloc = heap.alloc();
    let shared = heap.shared();

    // Stage 1: overlap reading `slot_path` (disk I/O on worker) with computing
    // `records_delta_inputs_digest` (CPU BLAKE3 on coordinator, where `program_in` stays local).
    let (slot_raw_res, inputs_digest) = if cx.workers() > 1 {
        let scope = cx.scope();
        let slot_handle = scope.may_overlap(
            "export: read BLZSLT01 sidecar",
            4 << 20,
            move |wcx: &Cx| -> Result<Result<Option<Vec<u8, SharedAlloc<'static>>>, OutputIoWorkerError>, core::convert::Infallible> {
                Ok(read_existing_output_shared(wcx, fs, slot_path, "BLZSLT01 slot table sidecar", None, shared))
            },
        );
        let digest = blaze_export::records_delta_inputs_digest(program_in, alloc);
        let slot_res = match slot_handle.join(cx) {
            Ok(res) => res.map_err(|e| e.into_cli_error(heap)),
            Err(_) => read_existing_output_shared(cx, fs, slot_path, "BLZSLT01 slot table sidecar", None, shared)
                .map_err(|e| e.into_cli_error(heap)),
        };
        let _ = scope.join(cx);
        (slot_res, digest)
    } else {
        let slot_res = read_existing_output_shared(cx, fs, slot_path, "BLZSLT01 slot table sidecar", None, shared)
            .map_err(|e| e.into_cli_error(heap));
        let digest = blaze_export::records_delta_inputs_digest(program_in, alloc);
        (slot_res, digest)
    };

    let Some(slot_raw) = slot_raw_res? else {
        return Ok(MachoDeltaAttempt::NeedFullLink { reason: DeltaSkipNote::NoBaseline });
    };
    let prev_slots = match SlotTable::decode(slot_raw.as_slice(), alloc) {
        Ok(table) => table,
        Err(err) => return Ok(MachoDeltaAttempt::NeedFullLink { reason: DeltaSkipNote::CorruptSidecar(err) }),
    };
    drop(slot_raw);
    if !prev_slots.has_full_meta() {
        return Ok(MachoDeltaAttempt::NeedFullLink { reason: DeltaSkipNote::MissingSlotMeta });
    }
    if inputs_digest != prev_slots.inputs_digest() {
        return Ok(MachoDeltaAttempt::NeedFullLink { reason: DeltaSkipNote::InputsChanged });
    }
    let total_fns = program_in.functions.len();
    if u32::try_from(total_fns).ok() != Some(prev_slots.user_fn_count()) {
        return Ok(MachoDeltaAttempt::NeedFullLink { reason: DeltaSkipNote::FunctionSetChanged });
    }

    // Stage 2: only now that sidecar metadata, inputs digest, and function count match, overlap
    // reading `prev_binary` (10-100 MB disk I/O on worker) with scanning per-function record
    // digests (CPU on coordinator, where `prev_slots` stays local).
    let (prev_binary_res, scan_res) = if cx.workers() > 1 {
        let scope = cx.scope();
        let bin_handle = scope.may_overlap(
            "export: read previous Mach-O binary",
            2 << 20,
            move |wcx: &Cx| -> Result<Result<Option<Vec<u8, SharedAlloc<'static>>>, OutputIoWorkerError>, core::convert::Infallible> {
                Ok(read_existing_output_shared(
                    wcx,
                    fs,
                    output_path,
                    "previous Mach-O executable",
                    Some(DELTA_READ_FRAME_RESERVE),
                    shared,
                ))
            },
        );
        let scan_res = scan_delta_changed_functions(program_in.functions, &prev_slots, shared);
        let bin_res = match bin_handle.join(cx) {
            Ok(res) => res.map_err(|e| e.into_cli_error(heap)),
            Err(_) => read_existing_output_shared(
                cx,
                fs,
                output_path,
                "previous Mach-O executable",
                Some(DELTA_READ_FRAME_RESERVE),
                shared,
            )
            .map_err(|e| e.into_cli_error(heap)),
        };
        let _ = scope.join(cx);
        (bin_res, scan_res)
    } else {
        let bin_res = read_existing_output_shared(
            cx,
            fs,
            output_path,
            "previous Mach-O executable",
            Some(DELTA_READ_FRAME_RESERVE),
            shared,
        )
        .map_err(|e| e.into_cli_error(heap));
        let scan_res = scan_delta_changed_functions(program_in.functions, &prev_slots, shared);
        (bin_res, scan_res)
    };

    let Some(prev_binary) = prev_binary_res? else {
        return Ok(MachoDeltaAttempt::NeedFullLink { reason: DeltaSkipNote::NoBaseline });
    };
    if prev_binary.as_slice().is_empty() {
        return Ok(MachoDeltaAttempt::NeedFullLink { reason: DeltaSkipNote::NoBaseline });
    }
    let changed = match scan_res {
        Ok(changed) => changed,
        Err(reason) => return Ok(MachoDeltaAttempt::NeedFullLink { reason }),
    };

    let changed_len = changed.len();
    let exceeds_ratio = total_fns >= 64 && changed_len.saturating_mul(4) > total_fns;
    if changed_len > MACHO_DELTA_MAX_CHANGED_FNS || exceeds_ratio {
        return Ok(MachoDeltaAttempt::NeedFullLink {
            reason: DeltaSkipNote::TooManyChanged { changed: changed_len, total: total_fns },
        });
    }

    match blaze_export::export_records_par_macho_delta(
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
            let exported = blaze_export::summarize_records_macho_delta(program_in, &updated_slots, bytes.as_slice())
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

/// Marks `output_path` executable (`0o755`) via safe `blaze_sys::posix` calls (`openat` + `fchmod`),
/// returning a `Send`-safe [`OutputIoWorkerError`].
#[cfg(unix)]
fn chmod_executable_send(output_path: &str, shared: SharedAlloc<'static>) -> Result<(), OutputIoWorkerError> {
    use blaze_sys::posix::io::{CWD, OpenFlags, openat};
    use blaze_sys::posix::proc::change_mode;

    let bytes = output_path.as_bytes();
    let mut buf = [0u8; 4096];
    if bytes.len() >= buf.len() || bytes.contains(&0) {
        return Err(OutputIoWorkerError::BadOutputPath {
            path: String::from_str_in(output_path, shared),
            why: OutputPathIssue::ContainsNulOrTooLong,
        });
    }
    let Some(dst) = buf.get_mut(..bytes.len()) else {
        return Err(OutputIoWorkerError::BadOutputPath {
            path: String::from_str_in(output_path, shared),
            why: OutputPathIssue::ContainsNulOrTooLong,
        });
    };
    dst.copy_from_slice(bytes);
    let Some(with_nul) = buf.get(..=bytes.len()) else {
        return Err(OutputIoWorkerError::BadOutputPath {
            path: String::from_str_in(output_path, shared),
            why: OutputPathIssue::ContainsNulOrTooLong,
        });
    };
    let Ok(cstr) = core::ffi::CStr::from_bytes_with_nul(with_nul) else {
        return Err(OutputIoWorkerError::BadOutputPath {
            path: String::from_str_in(output_path, shared),
            why: OutputPathIssue::ContainsNulOrTooLong,
        });
    };
    let fd = openat(CWD, blaze_sys::Path::new(cstr), OpenFlags::READ.with(OpenFlags::CLOSE_ON_EXEC), 0)
        .map_err(|errno| OutputIoWorkerError::Chmod { path: String::from_str_in(output_path, shared), errno })?;
    change_mode(fd.fd(), 0o755)
        .map_err(|errno| OutputIoWorkerError::Chmod { path: String::from_str_in(output_path, shared), errno })?;
    Ok(())
}

/// Marks `output_path` executable (`0o755`) via safe `blaze_sys::posix` calls (`openat` + `fchmod`).
#[cfg(unix)]
pub(super) fn chmod_executable(output_path: &str, heap: &'static blaze_own::Heap) -> Result<(), CliError> {
    chmod_executable_send(output_path, heap.shared()).map_err(|err| err.into_cli_error(heap))
}

#[cfg(unix)]
static PREALLOC_TMP_SEQ: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(0);

#[cfg(unix)]
fn copy_path_to_cstr<'b>(path: &str, buf: &'b mut [u8; 4096]) -> Option<&'b core::ffi::CStr> {
    let bytes = path.as_bytes();
    if bytes.len() >= buf.len() || bytes.contains(&0) {
        return None;
    }
    buf.get_mut(..bytes.len())?.copy_from_slice(bytes);
    *buf.get_mut(bytes.len())? = 0;
    core::ffi::CStr::from_bytes_with_nul(buf.get(..=bytes.len())?).ok()
}

/// Returns `true` iff `errno` means the underlying filesystem does not support block preallocation
/// (e.g. tmpfs, NFS, FUSE, SMB). Real space/quota/IO errors (`ENOSPC`, `EDQUOT`, `EFBIG`, `EIO`,
/// `EROFS`) always return `false` and are never hidden.
#[cfg(unix)]
#[inline]
fn is_preallocate_unsupported(errno: blaze_sys::Errno) -> bool {
    matches!(
        errno,
        blaze_sys::Errno::OpNotSupp
            | blaze_sys::Errno::NotSup
            | blaze_sys::Errno::NoSys
            | blaze_sys::Errno::Inval
            | blaze_sys::Errno::NoDev
    )
}

/// Pre-sizes newly created executable descriptor `fd` to `len` bytes using `blaze_sys`
/// (`F_PREALLOCATE` on macOS with contiguous -> non-contiguous retry; `fallocate` on Linux),
/// tolerating unsupported filesystems without hiding real `ENOSPC` / quota / I/O errors.
#[cfg(unix)]
fn preallocate_fd(fd: blaze_sys::Fd, len: u64) -> Result<(), blaze_sys::Errno> {
    if len == 0 {
        return Ok(());
    }
    #[cfg(target_os = "macos")]
    {
        use blaze_sys::posix::io::{AllocateFlags, Fstore, PosMode, preallocate};

        let Ok(length) = i64::try_from(len) else {
            return Err(blaze_sys::Errno::FBig);
        };
        let mut contig = Fstore {
            flags: AllocateFlags::CONTIGUOUS.with(AllocateFlags::ALL),
            posmode: PosMode::PHYSICAL_END,
            offset: 0,
            length,
            bytes_alloc: 0,
        };
        match preallocate(fd, &mut contig) {
            Ok(()) => Ok(()),
            // Fragmented volumes may refuse contiguous extent allocation; retry non-contiguous ALL.
            Err(blaze_sys::Errno::NoSpc | blaze_sys::Errno::Inval) => {
                let mut non_contig = Fstore {
                    flags: AllocateFlags::ALL,
                    posmode: PosMode::PHYSICAL_END,
                    offset: 0,
                    length,
                    bytes_alloc: 0,
                };
                match preallocate(fd, &mut non_contig) {
                    Ok(()) => Ok(()),
                    Err(err) if is_preallocate_unsupported(err) => Ok(()),
                    Err(err) => Err(err),
                }
            }
            Err(err) if is_preallocate_unsupported(err) => Ok(()),
            Err(err) => Err(err),
        }
    }
    #[cfg(target_os = "linux")]
    {
        use blaze_sys::posix::io::{FallocateFlags, fallocate};

        match fallocate(fd, FallocateFlags::NONE, 0, len) {
            Ok(()) => Ok(()),
            Err(err) if is_preallocate_unsupported(err) => Ok(()),
            Err(err) => Err(err),
        }
    }
    #[cfg(not(any(target_os = "macos", target_os = "linux")))]
    {
        let _ = (fd, len);
        Ok(())
    }
}

/// Atomically writes `bytes` to `output_path` via a same-directory staging file whose descriptor
/// is preallocated upfront (`F_PREALLOCATE` / `fallocate`), optionally marked `0o755`, closed with
/// error checking, and atomically renamed into place (Wild linker output preallocation pattern).
#[cfg(unix)]
fn write_preallocated_file_unix(
    output_path: &str,
    bytes: &[u8],
    executable: bool,
    shared: SharedAlloc<'static>,
) -> Result<(), OutputIoWorkerError> {
    use blaze_sys::posix::io::{CWD, OpenFlags, close, openat, write as sys_write};
    use blaze_sys::posix::proc::{Unlink, change_mode, rename_at, unlink_at};
    use blaze_text::Writes as _;

    let mut dst_buf = [0u8; 4096];
    let Some(dst_cstr) = copy_path_to_cstr(output_path, &mut dst_buf) else {
        return Err(OutputIoWorkerError::BadOutputPath {
            path: String::from_str_in(output_path, shared),
            why: OutputPathIssue::ContainsNulOrTooLong,
        });
    };
    let dst_sys = blaze_sys::Path::new(dst_cstr);

    let pid = blaze_sys::posix::thread::getpid();
    let open_flags = OpenFlags::WRITE
        .with(OpenFlags::CREATE)
        .with(OpenFlags::EXCLUSIVE)
        .with(OpenFlags::CLOSE_ON_EXEC);
    let create_mode = if executable { 0o755 } else { 0o644 };

    let mut tmp_str = String::with_capacity_in(output_path.len().saturating_add(48), shared);
    let mut tmp_buf = [0u8; 4096];
    let mut opened = None;
    let mut tmp_len = 0usize;
    for _ in 0..64u32 {
        let seq = PREALLOC_TMP_SEQ.fetch_add(1, core::sync::atomic::Ordering::Relaxed);
        tmp_str.clear();
        let _ = tmp_str.str(output_path).str(".blaze-tmp.").int(pid).str(".").int(seq);
        let Some(tmp_cstr) = copy_path_to_cstr(tmp_str.as_str(), &mut tmp_buf) else {
            return Err(OutputIoWorkerError::BadOutputPath {
                path: String::from_str_in(output_path, shared),
                why: OutputPathIssue::ContainsNulOrTooLong,
            });
        };
        match openat(CWD, blaze_sys::Path::new(tmp_cstr), open_flags, create_mode) {
            Ok(fd) => {
                tmp_len = tmp_str.len();
                opened = Some(fd);
                break;
            }
            Err(blaze_sys::Errno::Exist) => continue,
            Err(errno) => {
                return Err(OutputIoWorkerError::PreallocWrite {
                    path: String::from_str_in(output_path, shared),
                    what: "output executable openat",
                    errno,
                });
            }
        }
    }
    let Some(fd) = opened else {
        return Err(OutputIoWorkerError::PreallocWrite {
            path: String::from_str_in(output_path, shared),
            what: "output executable temp file creation",
            errno: blaze_sys::Errno::Exist,
        });
    };
    let Some(tmp_cstr) = tmp_buf
        .get(..=tmp_len)
        .and_then(|s| core::ffi::CStr::from_bytes_with_nul(s).ok())
    else {
        return Err(OutputIoWorkerError::BadOutputPath {
            path: String::from_str_in(output_path, shared),
            why: OutputPathIssue::ContainsNulOrTooLong,
        });
    };
    let tmp_sys = blaze_sys::Path::new(tmp_cstr);
    let cleanup = || {
        let _ = unlink_at(CWD, tmp_sys, Unlink::File).ok();
    };

    let total_len = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
    if let Err(errno) = preallocate_fd(fd.fd(), total_len) {
        drop(fd);
        cleanup();
        return Err(OutputIoWorkerError::PreallocWrite {
            path: String::from_str_in(output_path, shared),
            what: "output executable preallocate",
            errno,
        });
    }

    let mut written = 0usize;
    while written < bytes.len() {
        let Some(rest) = bytes.get(written..) else {
            break;
        };
        match sys_write(fd.fd(), rest) {
            Ok(0) => {
                drop(fd);
                cleanup();
                return Err(OutputIoWorkerError::PreallocWrite {
                    path: String::from_str_in(output_path, shared),
                    what: "output executable write",
                    errno: blaze_sys::Errno::Io,
                });
            }
            Ok(n) => written = written.saturating_add(n),
            Err(blaze_sys::Errno::Intr) => continue,
            Err(errno) => {
                drop(fd);
                cleanup();
                return Err(OutputIoWorkerError::PreallocWrite {
                    path: String::from_str_in(output_path, shared),
                    what: "output executable write",
                    errno,
                });
            }
        }
    }

    if executable
        && let Err(errno) = change_mode(fd.fd(), 0o755)
    {
        drop(fd);
        cleanup();
        return Err(OutputIoWorkerError::Chmod {
            path: String::from_str_in(output_path, shared),
            errno,
        });
    }

    if let Err(errno) = close(fd) {
        cleanup();
        return Err(OutputIoWorkerError::PreallocWrite {
            path: String::from_str_in(output_path, shared),
            what: "output executable close",
            errno,
        });
    }

    if let Err(errno) = rename_at(CWD, tmp_sys, CWD, dst_sys) {
        cleanup();
        return Err(OutputIoWorkerError::PreallocWrite {
            path: String::from_str_in(output_path, shared),
            what: "output executable rename",
            errno,
        });
    }

    Ok(())
}

#[cfg(all(test, unix))]
mod prealloc_tests {
    use core::fmt::Write as _;

    use blaze_own::{String, Vec};
    use blaze_sys::posix::io::{CWD, OpenFlags, openat, read as sys_read};
    use blaze_sys::posix::proc::{Unlink, stat_fd, unlink_at};

    use super::{
        copy_path_to_cstr, is_preallocate_unsupported, write_preallocated_file_unix,
    };

    fn read_file_and_mode(path: &str, shared: blaze_own::SharedAlloc<'static>) -> (Vec<u8, blaze_own::SharedAlloc<'static>>, u32) {
        let mut buf = [0u8; 4096];
        let cstr = copy_path_to_cstr(path, &mut buf).expect("valid path");
        let fd = openat(CWD, blaze_sys::Path::new(cstr), OpenFlags::READ.with(OpenFlags::CLOSE_ON_EXEC), 0)
            .expect("open written executable");
        let st = stat_fd(fd.fd()).expect("stat written executable");
        let mode = u32::from(st.st_mode) & 0o777;
        let mut out = Vec::new_in(shared);
        let mut chunk = [0u8; 4096];
        loop {
            let n = sys_read(fd.fd(), &mut chunk).expect("read written executable");
            if n == 0 {
                break;
            }
            out.extend_from_slice(&chunk[..n]);
        }
        (out, mode)
    }

    #[test]
    fn preallocating_writer_writes_bit_exact_executable_bytes_and_preserves_enospc() {
        // Unsupported-FS classification must never swallow real space/quota/IO errors.
        assert!(is_preallocate_unsupported(blaze_sys::Errno::OpNotSupp));
        assert!(is_preallocate_unsupported(blaze_sys::Errno::NotSup));
        assert!(is_preallocate_unsupported(blaze_sys::Errno::NoSys));
        assert!(is_preallocate_unsupported(blaze_sys::Errno::Inval));
        assert!(is_preallocate_unsupported(blaze_sys::Errno::NoDev));
        assert!(!is_preallocate_unsupported(blaze_sys::Errno::NoSpc));
        assert!(!is_preallocate_unsupported(blaze_sys::Errno::DQuot));
        assert!(!is_preallocate_unsupported(blaze_sys::Errno::FBig));
        assert!(!is_preallocate_unsupported(blaze_sys::Errno::Io));
        assert!(!is_preallocate_unsupported(blaze_sys::Errno::RoFs));

        let shared = blaze_own::testing::heap().shared();
        let tmp_dir = std::env::temp_dir();
        let pid = std::process::id();
        let mut path = String::new_in(shared);
        let dir_str = tmp_dir.to_str().expect("UTF-8 temp_dir");
        let sep = if dir_str.ends_with('/') { "" } else { "/" };
        let _ = write!(path, "{dir_str}{sep}blaze-prealloc-link-test-{pid}.bin").ok();

        // Multi-page non-aligned payload (64 KiB + 37 B) verifying full extent preallocation + write.
        let mut payload = Vec::with_capacity_in(65_536 + 37, shared);
        for i in 0..(65_536usize + 37) {
            payload.push(u8::try_from((i.wrapping_mul(131).wrapping_add(17)) & 0xFF).unwrap_or(0));
        }

        write_preallocated_file_unix(path.as_str(), payload.as_slice(), true, shared)
            .expect("preallocated executable write must succeed");
        let (read_back, mode) = read_file_and_mode(path.as_str(), shared);
        assert_eq!(read_back.as_slice(), payload.as_slice(), "written executable bytes must be bit-exact");
        assert_eq!(mode, 0o755, "written executable must have 0o755 mode");

        // Atomic replacement with a smaller payload verifies clean overwrite with exact size.
        let replacement = b"\x7fELF-prealloc-replacement-payload";
        write_preallocated_file_unix(path.as_str(), replacement, true, shared)
            .expect("atomic replacement via preallocated writer must succeed");
        let (read_rep, mode_rep) = read_file_and_mode(path.as_str(), shared);
        assert_eq!(read_rep.as_slice(), replacement.as_slice());
        assert_eq!(mode_rep, 0o755);

        // Zero-length payload edge case.
        write_preallocated_file_unix(path.as_str(), &[], true, shared)
            .expect("0-byte preallocated write must succeed");
        let (read_empty, _) = read_file_and_mode(path.as_str(), shared);
        assert!(read_empty.is_empty());

        let mut cbuf = [0u8; 4096];
        if let Some(cstr) = copy_path_to_cstr(path.as_str(), &mut cbuf) {
            let _ = unlink_at(CWD, blaze_sys::Path::new(cstr), Unlink::File).ok();
        }
    }
}
