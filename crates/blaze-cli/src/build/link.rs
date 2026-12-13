//! Parallel executable linking, incremental patch-linking, and atomic output publishing for
//! `blaze build`.

// Keep this host boundary in sync with bstd::io::bulk::NativeSliceWriter.
#[cfg(not(any(
    target_os = "macos",
    windows,
    all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
)))]
compile_error!("blaze executable linking requires a macOS, Windows, or Linux (aarch64 or x86_64) host");

use core::fmt;

use blaze_code::record::Symbol as CodeSymbol;
use blaze_export::{
    BulkIoBackend, BulkSliceWriter, DeltaRefusal, ExportError, ExportLinkTimes, ExportRunner,
    Exported, FileStamp, InPlacePatchOps, IncrementalLayoutConfig, IncrementalPatchResult,
    MemSliceSink, MemSliceWriter, PatchBatch, PatchCommitState, PatchEdit, Platform, RecordView,
    RecordsProgramIn, RelinkRequired, RunnerError, SequentialExportRunner, SliceOutputSink, SlotDirectory,
    SlotTable, SlotTableCodecError, plan_inplace_patch_par,
};
use blaze_own::{Alloc, SharedAlloc, String, Vec};
use bstd::Cx;
use bstd::int::Cast;
use bstd::fs::{Content, Dir, Durable, Fs, FsKind, ReadWrite};
use bstd::io::bulk::BulkError;
#[cfg(any(
    target_os = "macos",
    windows,
    all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
))]
use bstd::io::bulk::NativeSliceWriter;
#[cfg(any(target_os = "macos", windows))]
use bstd::io::bulk::SliceWriter;
#[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
use bstd::io::bulk::{BulkWriter, FixedSlabPool, FixedSlabPoolOpts, SlabPolicy};
use bstd::mem::Frame;
use bstd::path::Path;

use crate::CliError;
use crate::guarded::Scratch;
use crate::phases::Phases;

use super::error::{ExportCliError, OutputPathIssue, box_err, owned_fmt, owned_str};
use super::report_build_activity;

/// Sidecar file suffix for incremental executable patching.

pub(crate) const SLOTS_SIDECAR_SUFFIX: &str = ".blaze-slots";

/// Upper bound on changed functions eligible for incremental patching.
pub(super) const MACHO_DELTA_MAX_CHANGED_FNS: usize = 256;

/// Reason the incremental baseline could not be reused.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum DeltaSkipNote {
    CompactRelease,
    NoBaseline,
    CorruptSidecar(SlotTableCodecError),
    MissingSlotMeta,
    PlatformChanged,
    #[cfg(unix)]
    FileStampChanged,
    #[cfg(unix)]
    FileBusy,
    #[cfg(not(unix))]
    HostCannotPatch,
    InputsChanged,
    FunctionSetChanged,
    TooManyChanged { changed: usize, total: usize },
    RequestedFullLink,
    InPlaceRefused(RelinkRequired),
    Refused(DeltaRefusal),
}

/// Selects the AOT executable layout policy:
/// - Shipped `--release` builds use `IncrementalLayoutConfig::COMPACT` (0.0% runtime overhead,
///   pure direct `BL`/LTO calls, no padding or local function GOT).
/// - Non-release local AOT dev builds and explicit `--incremental-link` (including with
///   `--release` for local compiler iteration) use `IncrementalLayoutConfig::PADDED`.
pub(super) const fn select_incremental_layout(
    release: bool,
    incremental_link: bool,
) -> IncrementalLayoutConfig {
    if incremental_link || !release {
        IncrementalLayoutConfig::PADDED
    } else {
        IncrementalLayoutConfig::COMPACT
    }
}

impl fmt::Display for DeltaSkipNote {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            DeltaSkipNote::CompactRelease => {
                f.write_str("compact --release build (0.0% overhead; pass --incremental-link for padded-slot patching)")
            }
            DeltaSkipNote::NoBaseline => f.write_str("no prior executable or BLZSLT01 sidecar"),
            DeltaSkipNote::CorruptSidecar(err) => write!(f, "invalid BLZSLT01 sidecar: {err}"),
            DeltaSkipNote::MissingSlotMeta => f.write_str("BLZSLT01 sidecar lacks per-slot metadata"),
            DeltaSkipNote::PlatformChanged => f.write_str("baseline executable platform changed"),
            #[cfg(not(unix))]
            DeltaSkipNote::HostCannotPatch => f.write_str("native executable patching requires a Unix host"),
            #[cfg(unix)]
            DeltaSkipNote::FileStampChanged => f.write_str("baseline executable file stamp changed"),
            #[cfg(unix)]
            DeltaSkipNote::FileBusy => f.write_str("baseline executable is currently running (ETXTBSY)"),
            DeltaSkipNote::InputsChanged => f.write_str("non-text inputs (data, imports, TLS, profile, natives, or symtab) changed"),
            DeltaSkipNote::FunctionSetChanged => f.write_str("reached function set changed"),
            DeltaSkipNote::TooManyChanged { changed, total } => {
                write!(f, "{changed}/{total} functions changed (exceeds delta threshold)")
            }
            DeltaSkipNote::RequestedFullLink => {
                f.write_str("full link requested (`emit: standalone { link: full }`)")
            }
            DeltaSkipNote::InPlaceRefused(reason) => write!(f, "in-place patch refused: {reason}"),
            DeltaSkipNote::Refused(refusal) => write!(f, "{refusal}"),
        }
    }
}

/// Outcome of attempting an incremental AOT link.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum DeltaLinkReport {
    Patched { patched_fns: usize, total_fns: usize, touched_pages: usize, relocated_fns: usize },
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
            Platform::WindowsX86_64 | Platform::WindowsArm64 => "pe32+",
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
    // The legacy methods cannot report failed joins. Keep them entirely inline.
    fn for_each_chunk_mut<T: Send, F>(&self, out: &mut [T], min_chunk: usize, f: F)
    where
        F: Fn(usize, &mut [T]) + Sync,
    {
        SequentialExportRunner.for_each_chunk_mut(out, min_chunk, f);
    }

    fn try_for_each_chunk_mut<T: Send, F>(
        &self, out: &mut [T], min_chunk: usize, f: F,
    ) -> Result<(), RunnerError>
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
            return Ok(());
        }
        let max_chunks = (out.len() / min_chunk).max(1);
        let num_chunks = active.min(max_chunks);
        if num_chunks <= 1 {
            f(0, out);
            if let (Some(prog), Some(label)) = (self.progress.as_ref(), phase_label) {
                prog.maybe_emit(label, out.len(), out.len(), 1, true);
            }
            return Ok(());
        }
        let total_len = out.len();
        let done_items = core::sync::atomic::AtomicUsize::new(0);
        let done_ref = &done_items;
        let prog_ref = self.progress.as_ref();
        let chunk_len = total_len / num_chunks + usize::from(total_len % num_chunks != 0);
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
        let joined = super::join_export_workers(self.cx, handles);
        joined.and(scope.join(self.cx)).map_err(super::runner_error)?;
        if let (Some(prog), Some(label)) = (self.progress.as_ref(), phase_label) {
            prog.maybe_emit(label, total_len, total_len, num_chunks, true);
        }
        Ok(())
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
        SequentialExportRunner.map_splits_mut(buf, splits, results, f);
    }

    fn try_map_splits_mut<T: Send, R: Send, F>(
        &self,
        buf: &mut [T],
        splits: &[usize],
        results: &mut [Option<R>],
        f: F,
    ) -> Result<(), RunnerError>
    where
        F: Fn(usize, &mut [T]) -> R + Sync,
    {
        let num_parts = splits.len().saturating_sub(1);
        // The parallel override must enforce ExportRunner's partition contract
        // before borrowing any slices, including on the sequential path.
        super::validate_splits(buf.len(), splits, results.len())?;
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
            return Ok(());
        }
        let num_workers = active.min(num_parts);
        let done_parts = core::sync::atomic::AtomicUsize::new(0);
        let done_ref = &done_parts;
        let prog_ref = self.progress.as_ref();
        let parts_per_worker = num_parts / num_workers + usize::from(num_parts % num_workers != 0);
        let f_ref = &f;
        let scope = self.cx.scope();
        scope.narrow_workers(self.workers, bstd::task::Class::Foreground);
        let mut handles = Vec::with_capacity_in(num_workers, self.shared);
        let mut rest_buf = buf;
        let mut rest_res = results;
        let mut w_start = 0usize;
        while w_start < num_parts {
            let w_end = w_start.saturating_add(parts_per_worker).min(num_parts);
            let byte_start = splits[w_start];
            let byte_len = splits[w_end] - byte_start;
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
                    let mut prev = byte_start;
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
                        if local_done % 64 == 0 {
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
        let joined = super::join_export_workers(self.cx, handles);
        joined.and(scope.join(self.cx)).map_err(super::runner_error)?;
        if let (Some(prog), Some(label)) = (self.progress.as_ref(), phase_label) {
            prog.maybe_emit(label, num_parts, num_parts, num_workers, true);
        }
        Ok(())
    }

    fn now_ns(&self) -> u64 {
        self.phases.since(self.began)
    }
}

/// Published executable telemetry and the optional sidecar that still needs to be published.
pub(super) struct LinkedExport<'a> {
    // The caller can publish the sidecar on a worker while this guard stays alive.
    pub(super) output: LockedOutput<'a>,
    pub(super) next_slot_table_bytes: Option<blaze_ladder::Covariant<'static, blaze_own::cap::Vec<u8>>>,
    pub(super) exported: Exported,
    pub(super) link_times: ExportLinkTimes,
    pub(super) delta_report: DeltaLinkReport,
}

/// Links and publishes an executable and prepares any updated BLZSLT01 sidecar.
#[inline(never)]
#[expect(clippy::too_many_arguments, reason = "link phase joins platform, fs, output path, ProgramIn, worker budget, progress, and allocators")]
pub(super) fn link_export_program<'a>(
    cx: &Cx,
    fs: &Fs,
    workers: core::num::NonZeroU32,
    clock: &bstd::clock::Clock,
    platform: Platform,
    output_path: &'a str,
    program_in: &RecordsProgramIn<'_>,
    incremental_layout: IncrementalLayoutConfig,
    export_workers: usize,
    link_began: bstd::clock::Instant,
    link_mode: blaze_api::LinkMode,
    phases: &Phases,
    watch: &(dyn blaze_screen::Watch + Sync),
    frame: &Frame,
    heap: &'static blaze_own::Heap,
) -> Result<LinkedExport<'a>, CliError> {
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
    let output = LockedOutput::acquire(cx, fs, output_path, heap)?;
    let delta_runner = CliExportRunner { progress: None, ..export_runner };
    let patch_attempt = match (link_mode, incremental_layout.enabled) {
        (blaze_api::LinkMode::Full | blaze_api::LinkMode::Incremental, false) => {
            IncrementalPatchAttempt::NeedFullLink { reason: DeltaSkipNote::CompactRelease }
        }
        (blaze_api::LinkMode::Full, true) => {
            IncrementalPatchAttempt::NeedFullLink { reason: DeltaSkipNote::RequestedFullLink }
        }
        (blaze_api::LinkMode::Incremental, true) => try_incremental_patch_link(
            cx, fs, platform, output_path, output.slot_path(), program_in, frame, heap, &delta_runner,
        )?,
    };
    let (exported, link_times, delta_report, next_slot_table_bytes) = match patch_attempt {
        IncrementalPatchAttempt::Patched {
            exported, encoded_slots, link_times, patched_fns, total_fns, touched_pages, relocated_fns,
        } => (
            exported,
            link_times,
            DeltaLinkReport::Patched { patched_fns, total_fns, touched_pages, relocated_fns },
            encoded_slots,
        ),
        IncrementalPatchAttempt::NeedFullLink { reason } => {
            let _link_span = cx.span("export: parallel slice output");
            let alloc = heap.alloc();
            let export = |sink: &mut HostSliceOutputSink<'_>| {
                blaze_export::export_records_par_into_slices_with_slots(
                    program_in, &[], platform, incremental_layout, sink, alloc, &export_runner,
                )
            };
            let (result, stamp) = if cx.is_simulated() {
                let (dir, path) = output_location(cx, fs, output_path, heap.shared())
                    .map_err(|e| e.into_cli_error(heap))?;
                let mut sink = SimSliceOutputSink { cx, dir, path, alloc };
                (blaze_export::export_records_par_into_slices_with_slots(
                    program_in, &[], platform, incremental_layout, &mut sink, alloc, &export_runner,
                ), FileStamp::default())
            } else {
                let mut sink = HostSliceOutputSink {
                    cx,
                    output_path, shared: heap.shared(), stamp: FileStamp::default(),
                };
                let result = export(&mut sink);
                (result, sink.stamp)
            };
            let (exported, link_times, slots) = result
                .map_err(|e| e.into_cli_error(heap))?
                .map_err(|e| box_err(ExportCliError::Export(e), heap))?;
            let next_slot_table_bytes = if incremental_layout.enabled {
                match slots {
                    Some(mut slots) => {
                        slots.set_file_stamp(stamp);
                        slots.set_commit_state(PatchCommitState::Clean);
                        Some(encode_slots(&slots, frame, heap)?)
                    }
                    None => None,
                }
            } else {
                None
            };
            (exported, link_times, DeltaLinkReport::FullLink { reason }, next_slot_table_bytes)
        }
    };
    Ok(LinkedExport {
        output,
        next_slot_table_bytes, exported, link_times, delta_report,
    })
}

/// Bind the lock and snapshot to the same destination, including fast launcher clones.
pub(super) struct LockedOutput<'a> {
    path: &'a str,
    sidecar: crate::guarded::Guarded<'static, blaze_own::cap::String>,
    _lock: Option<OutputLock>,
}

impl<'a> LockedOutput<'a> {
    pub(super) fn acquire(
        cx: &Cx, fs: &Fs, path: &'a str, heap: &'static blaze_own::Heap,
    ) -> Result<Self, CliError> {
        ensure_output_parent_dir(cx, fs, path, heap)?;
        let sidecar = crate::guarded::format_scratch(heap.alloc(), format_args!("{path}{SLOTS_SIDECAR_SUFFIX}"));
        let lock = if cx.is_simulated() {
            None
        } else {
            Some(OutputLock::acquire(sidecar.0.as_str(), heap.shared()).map_err(|err| err.into_cli_error(heap))?)
        };
        Ok(Self { path, sidecar, _lock: lock })
    }

    pub(super) fn slot_path(&self) -> &str {
        self.sidecar.0.as_str()
    }

    pub(super) fn path(&self) -> &'a str {
        self.path
    }

    pub(super) fn snapshot<'f>(
        &self, cx: &Cx, fs: &Fs, frame: &'f Frame, heap: &'static blaze_own::Heap,
    ) -> Result<bstd::mem::Bytes<'f>, CliError> {
        read_existing_output_file(cx, fs, self.path, frame, "built artifact for BZST01 stream bundle", heap)?
            .ok_or_else(|| crate::prebuilt_run::stream_error_to_cli(&crate::prebuilt_run::StreamDriverError::BundleIoFailed))
    }
}

struct OutputLock {
    #[cfg(windows)]
    _file: std::fs::File,
    #[cfg(unix)]
    _fd: blaze_sys::posix::io::OwnedFd,
}

#[cfg(windows)]
impl OutputLock {
    fn acquire(sidecar_path: &str, shared: SharedAlloc<'static>) -> Result<Self, OutputIoWorkerError> {
        let path = crate::guarded::format_scratch(shared.local(), format_args!("{sidecar_path}.lock"));
        let file = std::fs::OpenOptions::new().read(true).write(true).create(true).truncate(false)
            .open(path.0.as_str()).map_err(|error| windows_output_error("open output lock", error))?;
        file.lock().map_err(|error| windows_output_error("lock output", error))?;
        Ok(Self { _file: file })
    }
}

#[cfg(unix)]
impl OutputLock {
    fn acquire(sidecar_path: &str, shared: SharedAlloc<'static>) -> Result<Self, OutputIoWorkerError> {
        use blaze_sys::Errno;
        use blaze_sys::posix::io::{LockOp, OpenFlags, flock, open};

        let path = crate::guarded::format_scratch(shared.local(), format_args!("{sidecar_path}.lock"));
        let path = path.0.as_str();
        let mut buf = [0; 4096];
        let sys_path = syscall_path(path, &mut buf, shared)?;
        let flags = OpenFlags::WRITE.with(OpenFlags::CREATE).with(OpenFlags::CLOSE_ON_EXEC);
        let fd = open(sys_path, flags, 0o644)
            .map_err(|errno| executable_io(path, "open output lock", errno, shared))?;
        loop {
            match flock(fd.fd(), LockOp::EXCLUSIVE) {
                Ok(()) => return Ok(Self { _fd: fd }),
                Err(Errno::Intr) => continue,
                Err(errno) => return Err(executable_io(path, "lock output", errno, shared)),
            }
        }
    }
}

struct SimSliceOutputSink<'a> {
    cx: &'a Cx,
    dir: Dir<ReadWrite>,
    path: Path,
    alloc: blaze_own::Alloc<'static>,
}

/// Reuses the in-memory writer while keeping publish failures in the host error type.
struct SimSliceWriter<'a>(MemSliceWriter<'a>);

impl BulkSliceWriter for SimSliceWriter<'_> {
    type Error = OutputIoWorkerError;

    fn backend(&self) -> BulkIoBackend {
        self.0.backend()
    }

    fn write_slice_at(&self, offset: u64, bytes: &[u8]) -> Result<(), Self::Error> {
        self.0.write_slice_at(offset, bytes).map_err(|_| OutputIoWorkerError::SliceRange)
    }

    fn read_slice_at(&self, offset: u64, dst: &mut [u8]) -> Result<(), Self::Error> {
        self.0.read_slice_at(offset, dst).map_err(|_| OutputIoWorkerError::SliceRange)
    }
}

impl SliceOutputSink for SimSliceOutputSink<'_> {
    type Error = OutputIoWorkerError;
    type Writer<'w> = SimSliceWriter<'w> where Self: 'w;

    fn write_slices<R>(
        &mut self,
        len: usize,
        emit: impl FnOnce(&Self::Writer<'_>) -> Result<R, ExportError>,
    ) -> Result<Result<R, ExportError>, Self::Error> {
        let mut bytes = with alloc = self.alloc { crate::guarded::Scratch::new() };
        let result = MemSliceSink::new(&mut bytes, self.alloc)
            .write_slices(len, |writer| emit(&SimSliceWriter(*writer)))
            .map_err(|_| OutputIoWorkerError::SliceRange)?;
        if result.is_ok() {
            self.dir.publish(self.cx, &self.path, Content::bytes(bytes.as_slice()), Durable::No)
                .map_err(OutputIoWorkerError::WriteOutput)?;
        }
        Ok(result)
    }
}

struct HostSliceOutputSink<'a> {
    cx: &'a Cx,
    output_path: &'a str,
    shared: SharedAlloc<'static>,
    stamp: FileStamp,
}

#[cfg(any(
    target_os = "macos",
    all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
))]
fn posix_slice_backend() -> BulkIoBackend {
    #[cfg(target_os = "linux")]
    return BulkIoBackend::LinuxIoUringFixed;
    #[cfg(target_os = "macos")]
    return BulkIoBackend::MacosParallelPwrite;
}

#[cfg(any(
    target_os = "macos",
    all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
))]
struct PosixNativeSliceWriter<'a> {
    fd: &'a blaze_sys::posix::io::OwnedFd,
    path: &'a str,
    shared: SharedAlloc<'static>,
    #[cfg(target_os = "linux")]
    cx: &'a Cx,
    #[cfg(target_os = "linux")]
    lanes: Vec<bstd::sync::Lock<Option<LinuxSliceLane>>, SharedAlloc<'static>>,
    #[cfg(target_os = "macos")]
    writer: NativeSliceWriter<'static>,
}

#[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
struct LinuxSliceLane {
    // Drop the ring before the registered slab.
    writer: NativeSliceWriter<'static>,
    slab: FixedSlabPool,
}

#[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
impl LinuxSliceLane {
    const SLOT_BYTES: usize = 256 << 10;

    fn new(fd: blaze_sys::Fd) -> Result<Self, BulkError> {
        let fd = blaze_sys::posix::io::dup_at_least(fd, 0, true)
            .map_err(|errno| BulkError::Os { op: bstd::io::bulk::BulkOp::Open, errno })?;
        let writer = NativeSliceWriter::from_owned_fd_worker_pool(fd)?;
        let slab = FixedSlabPool::try_new(FixedSlabPoolOpts {
            slot_bytes: Self::SLOT_BYTES,
            slot_count: 1,
            policy: SlabPolicy::StandardAligned,
        })?;
        Ok(Self { writer, slab })
    }
}

#[cfg(any(
    target_os = "macos",
    all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
))]
impl<'a> PosixNativeSliceWriter<'a> {
    fn new(
        fd: &'a blaze_sys::posix::io::OwnedFd,
        sink: &'a HostSliceOutputSink<'_>,
        len: Option<usize>,
    ) -> Result<Self, OutputIoWorkerError> {
        let error = |error| bulk_output_error(sink.output_path, error, sink.shared);
        #[cfg(target_os = "linux")]
        {
            if let Some(len) = len {
                NativeSliceWriter::prepare_file(fd.fd(), Cast::<usize, u64>::widen(len)).map_err(error)?;
            }
            // Bound total pinned buffers to 4 MiB. A patch emitter runs sequentially.
            let lanes = len.map_or(1, |len| {
                let slot = LinuxSliceLane::SLOT_BYTES;
                (len / slot + usize::from(len % slot != 0))
                    .min(bstd::int::idx(sink.cx.workers()))
                    .clamp(1, 16)
            });
            let mut ring_lanes = Vec::with_capacity_in(lanes, sink.shared);
            ring_lanes.resize_with(lanes, || bstd::sync::Lock::new("export: fixed write ring", None));
            Ok(Self { fd, path: sink.output_path, shared: sink.shared, cx: sink.cx, lanes: ring_lanes })
        }
        #[cfg(target_os = "macos")]
        {
            let duplicate = blaze_sys::posix::io::dup_at_least(fd.fd(), 0, true)
                .map_err(|errno| executable_io(sink.output_path, "duplicate executable descriptor", errno, sink.shared))?;
            let mut writer = NativeSliceWriter::from_owned_fd(duplicate);
            if let Some(len) = len {
                writer.prepare_output(Cast::<usize, u64>::widen(len)).map_err(error)?;
            }
            Ok(Self { fd, path: sink.output_path, shared: sink.shared, writer })
        }
    }

    fn sync_full(&mut self) -> Result<(), OutputIoWorkerError> {
        #[cfg(target_os = "linux")]
        return blaze_sys::posix::io::fsync(self.fd.fd())
            .map_err(|errno| executable_io(self.path, "sync executable", errno, self.shared));
        #[cfg(target_os = "macos")]
        self.writer.sync_full().map_err(|error| bulk_output_error(self.path, error, self.shared))
    }
}

#[cfg(any(
    target_os = "macos",
    all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
))]
impl BulkSliceWriter for PosixNativeSliceWriter<'_> {
    type Error = OutputIoWorkerError;

    fn backend(&self) -> BulkIoBackend {
        posix_slice_backend()
    }

    fn write_slice_at(&self, offset: u64, bytes: &[u8]) -> Result<(), Self::Error> {
        let error = |error| bulk_output_error(self.path, error, self.shared);
        #[cfg(target_os = "linux")]
        {
            if bytes.is_empty() {
                return Ok(());
            }
            let stripe = offset / Cast::<usize, u64>::widen(LinuxSliceLane::SLOT_BYTES);
            let lane = stripe.checked_rem(Cast::<usize, u64>::widen(self.lanes.len())).ok_or(OutputIoWorkerError::SliceRange)?;
            let index = usize::try_from(lane).map_err(|_| OutputIoWorkerError::SliceRange)?;
            let mut slot = self.lanes.get(index).ok_or(OutputIoWorkerError::SliceRange)?.lock(self.cx)
                .map_err(OutputIoWorkerError::WriteRingStopped)?;
            let lane = match &mut *slot {
                Some(lane) => lane,
                vacant => vacant.insert(LinuxSliceLane::new(self.fd.fd()).map_err(error)?),
            };
            lane.writer.write_slice_at(&mut lane.slab, offset, bytes).map(|_| ()).map_err(error)
        }
        #[cfg(target_os = "macos")]
        self.writer.write_positioned_slice(offset, bytes).map(|_| ()).map_err(error)
    }

    fn read_slice_at(&self, offset: u64, dst: &mut [u8]) -> Result<(), Self::Error> {
        bstd::io::bulk::read_output_slice_at(self.fd.fd(), offset, dst)
            .map_err(|error| bulk_output_error(self.path, error, self.shared))
    }
}

#[cfg(any(
    target_os = "macos",
    all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
))]
impl SliceOutputSink for HostSliceOutputSink<'_> {
    type Error = OutputIoWorkerError;
    type Writer<'w> = PosixNativeSliceWriter<'w> where Self: 'w;

    fn write_slices<R>(
        &mut self,
        len: usize,
        emit: impl FnOnce(&Self::Writer<'_>) -> Result<R, ExportError>,
    ) -> Result<Result<R, ExportError>, Self::Error> {
        use blaze_sys::posix::io::{CWD, OpenFlags, close, openat};
        use blaze_sys::posix::proc::{Unlink, change_mode, rename_at, unlink_at};

        let output = self.output_path;
        let shared = self.shared;
        let stage = executable_stage_path(output, u32::from_ne_bytes(blaze_sys::posix::thread::getpid().to_ne_bytes()), shared);
        let mut stage_buf = [0; 4096];
        let mut output_buf = [0; 4096];
        let stage = syscall_path(stage.as_str(), &mut stage_buf, shared)?;
        let final_name = syscall_path(output, &mut output_buf, shared)?;
        let error = |what, errno| executable_io(output, what, errno, shared);
        let flags = OpenFlags::READ_WRITE.with(OpenFlags::CREATE)
            .with(OpenFlags::EXCLUSIVE).with(OpenFlags::CLOSE_ON_EXEC);
        let fd = openat(CWD, stage, flags, 0o755)
            .map_err(|errno| error("create executable staging file", errno))?;

        let _backend_span = self.cx.span(posix_slice_backend().name());
        let result = (|| {
            let mut writer = PosixNativeSliceWriter::new(&fd, self, Some(len))?;
            let result = emit(&writer);
            if result.is_ok() {
                change_mode(fd.fd(), 0o755).map_err(|errno| error("mark staged executable", errno))?;
                writer.sync_full()?;
            }
            drop(writer);
            close(fd).map_err(|errno| error("close staged executable", errno))?;
            if result.is_ok() {
                rename_at(CWD, stage, CWD, final_name)
                    .map_err(|errno| error("publish executable", errno))?;
            }
            Ok(result)
        })();
        if matches!(&result, Ok(Ok(_))) {
            // Rename consumed the staging name. Never unlink it on a later stat failure.
            self.stamp = executable_stamp(output, shared)?;
        } else if let Err(why) = unlink_at(CWD, stage, Unlink::File) {
            bstd::error::ignored(why, super::error::Ignore::StageCleanup);
        }
        result
    }
}

#[cfg(windows)]
struct WindowsHostSliceWriter<'a> {
    writer: NativeSliceWriter<'static>,
    path: &'a str,
    shared: SharedAlloc<'static>,
}

#[cfg(windows)]
fn windows_output_error(what: &'static str, error: std::io::Error) -> OutputIoWorkerError {
    OutputIoWorkerError::WindowsExecutableIo { what, error }
}

#[cfg(windows)]
impl BulkSliceWriter for WindowsHostSliceWriter<'_> {
    type Error = OutputIoWorkerError;

    fn backend(&self) -> BulkIoBackend {
        BulkIoBackend::WindowsOverlapped
    }

    fn write_slice_at(&self, offset: u64, src: &[u8]) -> Result<(), Self::Error> {
        self.writer.write_positioned_slice(offset, src).map(|_| ())
            .map_err(|error| bulk_output_error(self.path, error, self.shared))
    }

    fn read_slice_at(&self, offset: u64, dst: &mut [u8]) -> Result<(), Self::Error> {
        self.writer.read_positioned_slice(offset, dst)
            .map_err(|error| bulk_output_error(self.path, error, self.shared))
    }
}

#[cfg(windows)]
impl SliceOutputSink for HostSliceOutputSink<'_> {
    type Error = OutputIoWorkerError;
    type Writer<'w> = WindowsHostSliceWriter<'w> where Self: 'w;

    fn write_slices<R>(
        &mut self,
        len: usize,
        emit: impl FnOnce(&Self::Writer<'_>) -> Result<R, ExportError>,
    ) -> Result<Result<R, ExportError>, Self::Error> {
        let output = self.output_path;
        let shared = self.shared;
        let stage = executable_stage_path(output, std::process::id(), shared);
        let stage = stage.as_str();
        let error = |error| bulk_output_error(output, error, shared);
        let mut writer = WindowsHostSliceWriter {
            writer: NativeSliceWriter::create_new(stage.as_bytes()).map_err(error)?,
            path: output,
            shared,
        };
        let _backend_span = self.cx.span(writer.backend().name());
        let result = (move || {
            writer.writer.prepare_output(Cast::<usize, u64>::widen(len)).map_err(error)?;
            let result = emit(&writer);
            if result.is_ok() {
                writer.writer.sync_full().map_err(error)?;
            }
            drop(writer);
            if result.is_ok() {
                std::fs::rename(stage, output)
                    .map_err(|error| windows_output_error("publish executable", error))?;
            }
            Ok(result)
        })();
        if !matches!(&result, Ok(Ok(_))) {
            if let Err(why) = std::fs::remove_file(stage) {
                bstd::error::ignored(why, super::error::Ignore::StageCleanup);
            }
        }
        result
    }
}

fn bulk_output_error(path: &str, error: BulkError, shared: SharedAlloc<'static>) -> OutputIoWorkerError {
    OutputIoWorkerError::BulkExecutableIo { path: String::from_str_in(path, shared), error }
}

fn executable_stage_path(output: &str, pid: u32, shared: SharedAlloc<'static>) -> String<SharedAlloc<'static>> {
    use blaze_text::Writes as _;
    use core::sync::atomic::{AtomicU64, Ordering};

    static SEQ: AtomicU64 = AtomicU64::new(0);
    let seq = SEQ.fetch_add(1, Ordering::Relaxed);
    let mut stage = String::new_in(shared);
    stage.str(output).str(".blaze-link.").int(pid).str(".").int(seq);
    stage
}

fn encode_slots(
    slots: &SlotTable<'_>,
    frame: &Frame,
    heap: &'static blaze_own::Heap,
) -> Result<blaze_ladder::Covariant<'static, blaze_own::cap::Vec<u8>>, CliError> {
    let alloc = heap.alloc();
    with alloc = alloc { slots.encode() }.map(|bytes| blaze_ladder::Covariant::new(bytes, alloc)).map_err(|why| {
        box_err(
            ExportCliError::Decode {
                symbol: [0; 32],
                what: "BLZSLT01 slot table encode",
                shown: owned_fmt(format_args!("{why}"), frame, heap.alloc()),
            },
            heap,
        )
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
    ExecutableIo {
        path: String<SharedAlloc<'static>>,
        what: &'static str,
        errno: blaze_sys::Errno,
    },
    BulkExecutableIo { path: String<SharedAlloc<'static>>, error: BulkError },
    SliceRange,
    #[cfg(windows)]
    WindowsExecutableIo { what: &'static str, error: std::io::Error },
    #[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
    WriteRingStopped(bstd::Stopped),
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
            OutputIoWorkerError::ExecutableIo { path, what, errno } => {
                let shown = super::error::ErrorText::format(
                    format_args!("`{}`: {} ({}): {}", path.as_str(), errno.name(), errno.raw(), errno.what()),
                    heap.alloc(),
                );
                ExportCliError::Decode { symbol: [0; 32], what, shown }
            }
            OutputIoWorkerError::SliceRange => ExportCliError::Decode {
                symbol: [0; 32],
                what: "executable slice range",
                shown: owned_str("slice extends beyond the executable", heap.alloc()),
            },
            OutputIoWorkerError::BulkExecutableIo { path, error } => ExportCliError::Decode {
                symbol: [0; 32],
                what: "native executable I/O",
                shown: super::error::ErrorText::format(
                    format_args!("`{}`: {error}", path.as_str()), heap.alloc()),
            },
            #[cfg(windows)]
            OutputIoWorkerError::WindowsExecutableIo { what, error } => ExportCliError::Decode {
                symbol: [0; 32],
                what,
                shown: super::error::ErrorText::format(format_args!("{error}"), heap.alloc()),
            },
            #[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
            OutputIoWorkerError::WriteRingStopped(stopped) => ExportCliError::Decode {
                symbol: [0; 32],
                what: "export fixed write ring",
                shown: super::error::ErrorText::format(format_args!("{stopped}"), heap.alloc()),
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
            if cx.is_simulated() {
                let below = blaze_paths::strip_absolute_prefix(parent).expect("parsed absolute output parent");
                let base = if below.is_empty() {
                    fs.root()
                } else {
                    let path = Path::new(below).map_err(OutputIoWorkerError::OutputPath)?;
                    fs.home(cx, "/", &path).map_err(OutputIoWorkerError::OutputHome)?
                };
                match base.make_dir(cx, &dir_path, Durable::No) {
                    Ok(_) => {}
                    Err(err) if err.kind == FsKind::Exists => {}
                    Err(err) => return Err(OutputIoWorkerError::WriteOutput(err)),
                }
            }
            #[cfg(windows)]
            if !cx.is_simulated() {
                // Fs::home opens a capability for a directory that may not exist yet.
                // The native executable writer creates its staging file directly in it.
                std::fs::create_dir_all(std::path::Path::new(parent).join(dir))
                    .map_err(|error| windows_output_error("create executable parent", error))?;
            }
            #[cfg(unix)]
            if !cx.is_simulated() {
                let path = crate::guarded::format_scratch(shared.local(), format_args!("{}/{dir}", parent.trim_end_matches('/')));
                let mut buf = [0; 4096];
                let sys_path = syscall_path(path.0.as_str(), &mut buf, shared)?;
                match blaze_sys::posix::proc::make_dir_mode(sys_path, 0o777) {
                    Ok(()) | Err(blaze_sys::Errno::Exist) => {}
                    Err(errno) => return Err(executable_io(path.0.as_str(), "create executable parent", errno, shared)),
                }
            }
        }
    }
    Ok(())
}

fn output_location(
    cx: &Cx,
    fs: &Fs,
    path: &str,
    shared: SharedAlloc<'static>,
) -> Result<(Dir<ReadWrite>, Path), OutputIoWorkerError> {
    let mut normalized = String::new_in(shared);
    let target = fs_output_target(cx, path, &mut normalized).map_err(|why| OutputIoWorkerError::BadOutputPath {
        path: String::from_str_in(path, shared),
        why,
    })?;
    match target {
        OutputTarget::Relative(rel) => Ok((fs.root(), Path::new(rel).map_err(OutputIoWorkerError::OutputPath)?)),
        OutputTarget::Absolute { parent, dir, file } => {
            let dir = Path::new(dir).map_err(OutputIoWorkerError::OutputPath)?;
            let path = Path::new(file).map_err(OutputIoWorkerError::OutputPath)?;
            let dir = fs.home(cx, parent, &dir).map_err(OutputIoWorkerError::OutputHome)?;
            Ok((dir, path))
        }
    }
}

fn publish_slot_table(
    cx: &Cx,
    fs: &Fs,
    path: &str,
    bytes: &[u8],
    durable: Durable,
    shared: SharedAlloc<'static>,
) -> Result<(), OutputIoWorkerError> {
    let (dir, path) = output_location(cx, fs, path, shared)?;
    dir.publish(cx, &path, Content::bytes(bytes), durable).map_err(OutputIoWorkerError::WriteOutput)?;
    Ok(())
}

fn read_slot_table_shared(
    cx: &Cx,
    fs: &Fs,
    path: &str,
    shared: SharedAlloc<'static>,
) -> Result<Option<Vec<u8, SharedAlloc<'static>>>, OutputIoWorkerError> {
    let (dir, path) = output_location(cx, fs, path, shared)?;
    let mut bytes = bstd::mem::Bytes::new_in(cx.frame(), "BLZSLT01 slot table sidecar");
    match dir.read_all(cx, &path, &mut bytes) {
        Ok(_) => {
            let mut out = Vec::with_capacity_in(bytes.len(), shared);
            out.extend_from_slice(bytes.as_slice());
            Ok(Some(out))
        }
        Err(err) if err.kind == FsKind::NotFound => Ok(None),
        Err(err) => Err(OutputIoWorkerError::ReadOutput(err)),
    }
}

/// Publishes the clean sidecar after the executable is published. The caller can overlap
/// this with the store checkpoint.
#[inline(never)]
pub(super) fn write_export_outputs_slices_send(
    cx: &Cx,
    fs: &Fs,
    (path, bytes): (&str, &[u8]),
    phases: &Phases,
    shared: SharedAlloc<'static>,
) -> Result<u64, OutputIoWorkerError> {
    let io_began = phases.now();
    publish_slot_table(cx, fs, path, bytes, Durable::No, shared)?;
    Ok(phases.since(io_began))
}

#[inline(never)]
pub(super) fn write_export_outputs(
    cx: &Cx,
    fs: &Fs,
    linked: &LinkedExport<'_>,
    phases: &Phases,
    heap: &'static blaze_own::Heap,
) -> Result<u64, CliError> {
    let Some(bytes) = linked.next_slot_table_bytes.as_deref() else { return Ok(0) };
    write_export_outputs_slices_send(cx, fs, (linked.output.slot_path(), bytes), phases, heap.shared())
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
    let below = blaze_paths::strip_absolute_prefix(raw);
    let drive = below.is_some() && !raw.starts_with('/');
    if raw.ends_with('/') || (drive && raw.ends_with('\\')) {
        return Err(OutputPathIssue::IsDirectory);
    }
    if let Some(below) = below {
        let root_len = raw.len() - below.len();
        let (folder, file) = if drive { blaze_paths::split_parent(raw) } else { raw.rsplit_once('/') }
            .ok_or(OutputPathIssue::NoSeparator)?;
        if file.is_empty() || file == "." || file == ".." {
            return Err(OutputPathIssue::InvalidFileName);
        }
        if folder.len() < root_len {
            return Err(OutputPathIssue::FilesystemRoot);
        }
        let (parent, dir) = if drive { blaze_paths::split_parent(folder) } else { folder.rsplit_once('/') }
            .ok_or(OutputPathIssue::InvalidDirectory)?;
        // The last split consumes the root separator for /dir/file and D:\dir\file.
        // Keep it: D: alone denotes the drive's current directory.
        let parent = if parent.len() < root_len { &raw[..root_len] } else { parent };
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

/// bstd paths below a root use forward slashes, including simulated home directories.
fn fs_output_target<'a>(
    cx: &Cx,
    raw: &'a str,
    normalized: &'a mut String<SharedAlloc<'static>>,
) -> Result<OutputTarget<'a>, OutputPathIssue> {
    let target = parse_output_target(raw)?;
    let normalize = match target {
        OutputTarget::Absolute { parent, .. } if !parent.starts_with('/') => {
            // A native Unix writer would interpret the same drive path as a relative name.
            if !cfg!(windows) && !cx.is_simulated() {
                return Err(OutputPathIssue::InvalidDirectory);
            }
            cx.is_simulated() && parent.contains('\\')
        }
        OutputTarget::Absolute { .. } => false,
        OutputTarget::Relative(_) => cfg!(windows) && raw.contains('\\') && !raw.starts_with('\\'),
    };
    if normalize {
        for c in raw.chars() {
            normalized.push(if c == '\\' { '/' } else { c });
        }
        parse_output_target(normalized.as_str())
    } else {
        Ok(target)
    }
}

/// Ensures the parent directory of `output_path` exists before zero-copy cloning a JIT launcher
/// directly into place.
pub(super) fn ensure_output_parent_dir(cx: &Cx, fs: &Fs, output_path: &str, heap: &'static blaze_own::Heap) -> Result<(), CliError> {
    let mut normalized = String::new_in(heap.shared());
    let target = fs_output_target(cx, output_path, &mut normalized).map_err(|why| {
        box_err(ExportCliError::BadOutputPath { path: owned_str(output_path, heap.alloc()), why }, heap)
    })?;
    ensure_output_parent_dir_send(cx, fs, target, heap.shared())
        .map_err(|err| err.into_cli_error(heap))
}

/// The JIT driver holds LockedOutput across both this publisher and direct launcher cloning.
/// Reacquiring here would deadlock on a second descriptor for the same lock file.
pub(super) fn write_executable(cx: &Cx, fs: &Fs, output_path: &str, bytes: &[u8], heap: &'static blaze_own::Heap) -> Result<(), CliError> {
    let (dir, path) = output_location(cx, fs, output_path, heap.shared())
        .map_err(|err| err.into_cli_error(heap))?;
    dir.publish(cx, &path, Content::bytes(bytes), Durable::No)
        .map_err(|err| box_err(ExportCliError::WriteOutput(err), heap))?;
    #[cfg(unix)]
    if !cx.is_simulated() {
        chmod_executable(output_path, heap)?;
    }
    Ok(())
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
    let (dir, path) = output_location(cx, fs, path_str, heap.shared())
        .map_err(|err| err.into_cli_error(heap))?;
    let mut bytes = bstd::mem::Bytes::new_in(frame, label);
    let read_res = dir.read_all(cx, &path, &mut bytes);
    match read_res {
        Ok(_) => Ok(Some(bytes)),
        Err(err) if err.kind == FsKind::NotFound => Ok(None),
        Err(err) => Err(box_err(ExportCliError::ReadOutput(err), heap)),
    }
}

/// A successful attempt carries an executable that is already at its final path.
pub(super) enum IncrementalPatchAttempt<'a> {
    Patched {
        link_times: ExportLinkTimes,
        relocated_fns: usize,
        exported: Exported,
        encoded_slots: Option<blaze_ladder::Covariant<'a, blaze_own::cap::Vec<u8>>>,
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
) -> Result<crate::guarded::Scratch<'static, (CodeSymbol, RecordView<'p>)>, DeltaSkipNote>
using alloc: blaze_own::Alloc<'static> {
    let mut seen_slots = crate::guarded::Scratch::with_capacity(prev_slots.slots().len());
    seen_slots.resize(prev_slots.slots().len(), false);
    let mut changed = crate::guarded::Scratch::new();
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

enum ExecutablePatch<'a> {
    Fixed(InPlacePatchOps<'a>),
    Overflow(PatchBatch<'a>),
}

/// Checks sidecar eligibility before accessing the previous executable. A successful patch
/// publishes its image here, leaving only the clean sidecar for the caller to publish.
#[expect(clippy::too_many_arguments, reason = "patch coordinator joins target, fs, output paths, program, allocator, and runner")]
pub(super) fn try_incremental_patch_link<R: ExportRunner>(
    cx: &Cx,
    fs: &Fs,
    platform: Platform,
    output_path: &str,
    slot_path: &str,
    program_in: &RecordsProgramIn<'_>,
    err_frame: &Frame,
    heap: &'static blaze_own::Heap,
    runner: &R,
) -> Result<IncrementalPatchAttempt<'static>, CliError> {
    let _delta_span = cx.span("export: incremental patch link");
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
                Ok(read_slot_table_shared(wcx, fs, slot_path, shared))
            },
        );
        let digest = blaze_export::records_delta_inputs_digest(program_in, alloc);
        let joined = slot_handle.join(cx);
        let slot_res = super::export_task_result(joined, scope.join(cx), "BLZSLT01 sidecar read", heap)
            .and_then(|res| res.map_err(|e| e.into_cli_error(heap)));
        (slot_res, digest)
    } else {
        let slot_res = read_slot_table_shared(cx, fs, slot_path, shared)
            .map_err(|e| e.into_cli_error(heap));
        let digest = blaze_export::records_delta_inputs_digest(program_in, alloc);
        (slot_res, digest)
    };

    let Some(slot_raw) = slot_raw_res? else {
        return Ok(IncrementalPatchAttempt::NeedFullLink { reason: DeltaSkipNote::NoBaseline });
    };
    let prev_slots = match SlotTable::decode(slot_raw.as_slice(), alloc) {
        Ok(table) => table,
        Err(err) => return Ok(IncrementalPatchAttempt::NeedFullLink { reason: DeltaSkipNote::CorruptSidecar(err) }),
    };
    drop(slot_raw);
    if prev_slots.commit_state() == PatchCommitState::InProgress {
        return Ok(IncrementalPatchAttempt::NeedFullLink { reason: DeltaSkipNote::Refused(DeltaRefusal::PatchInProgress) });
    }
    if prev_slots.platform() != platform {
        return Ok(IncrementalPatchAttempt::NeedFullLink { reason: DeltaSkipNote::PlatformChanged });
    }
    if !prev_slots.has_full_meta() {
        return Ok(IncrementalPatchAttempt::NeedFullLink { reason: DeltaSkipNote::MissingSlotMeta });
    }
    if inputs_digest != prev_slots.inputs_digest() {
        return Ok(IncrementalPatchAttempt::NeedFullLink { reason: DeltaSkipNote::InputsChanged });
    }
    let total_fns = program_in.functions.len();
    if u32::try_from(total_fns).ok() != Some(prev_slots.user_fn_count()) {
        return Ok(IncrementalPatchAttempt::NeedFullLink { reason: DeltaSkipNote::FunctionSetChanged });
    }

    let scan = with alloc = alloc { scan_delta_changed_functions(program_in.functions, &prev_slots) };
    let changed = match scan {
        Ok(changed) => changed,
        Err(reason) => return Ok(IncrementalPatchAttempt::NeedFullLink { reason }),
    };
    let changed_len = changed.len();
    let exceeds_ratio = total_fns >= 64 && changed_len.saturating_mul(4) > total_fns;
    if changed_len > MACHO_DELTA_MAX_CHANGED_FNS || exceeds_ratio {
        return Ok(IncrementalPatchAttempt::NeedFullLink {
            reason: DeltaSkipNote::TooManyChanged { changed: changed_len, total: total_fns },
        });
    }

    let image_len = usize::try_from(prev_slots.image_len())
        .ok()
        .filter(|&len| len != 0);
    let Some(image_len) = image_len else {
        return Ok(IncrementalPatchAttempt::NeedFullLink { reason: DeltaSkipNote::Refused(DeltaRefusal::ImageMismatch) });
    };
    let summarize = |slots: &SlotTable<'_>| {
        blaze_export::summarize_records_incremental(program_in, slots, image_len)
            .map_err(|error| box_err(ExportCliError::Export(error), heap))
    };
    let unchanged = || {
        Ok(IncrementalPatchAttempt::Patched {
            exported: summarize(&prev_slots)?,
            link_times: ExportLinkTimes::default(),
            encoded_slots: None,
            patched_fns: 0,
            relocated_fns: 0,
            total_fns,
            touched_pages: 0,
        })
    };
    let simulated = cx.is_simulated();
    #[cfg(not(unix))]
    if !simulated {
        return Ok(IncrementalPatchAttempt::NeedFullLink { reason: DeltaSkipNote::HostCannotPatch });
    }
    #[cfg(any(
        target_os = "macos",
        all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
    ))]
    if !simulated {
        match executable_stamp(output_path, shared) {
            Ok(stamp) if stamp == prev_slots.file_stamp() && stamp.len == prev_slots.image_len() => {}
            Ok(_) | Err(OutputIoWorkerError::ExecutableIo { errno: blaze_sys::Errno::NoEnt, .. }) => {
                return Ok(IncrementalPatchAttempt::NeedFullLink { reason: DeltaSkipNote::FileStampChanged });
            }
            Err(error) => return Err(error.into_cli_error(heap)),
        }
        if changed.is_empty() {
            return unchanged();
        }
    }

    let (dir, path) = output_location(cx, fs, output_path, shared).map_err(|e| e.into_cli_error(heap))?;
    let mapped = match dir.map_read(cx, &path) {
        Ok(image) => image,
        Err(error) if error.kind == FsKind::NotFound => {
            return Ok(IncrementalPatchAttempt::NeedFullLink { reason: DeltaSkipNote::NoBaseline });
        }
        Err(error) => return Err(OutputIoWorkerError::ReadOutput(error).into_cli_error(heap)),
    };
    if mapped.bytes().len() != image_len {
        return Ok(IncrementalPatchAttempt::NeedFullLink { reason: DeltaSkipNote::Refused(DeltaRefusal::ImageMismatch) });
    }

    let relink = |reason| IncrementalPatchAttempt::NeedFullLink {
        reason: DeltaSkipNote::InPlaceRefused(reason),
    };
    let fixed = SlotDirectory::new(&prev_slots).and_then(|dir| {
        let edits = with alloc = alloc {
            let mut edits = Scratch::with_capacity(changed_len);
            for &(symbol, record) in changed.as_slice() {
                edits.push(PatchEdit::from_record(symbol, record));
            }
            edits
        };
        plan_inplace_patch_par(mapped.bytes(), &dir, edits.as_slice(), alloc, runner)
    });
    let patch = match fixed {
        Ok(ops) => ExecutablePatch::Fixed(ops),
        Err(RelinkRequired::SlotOverflow { .. }) => {
            match blaze_export::plan_records_par_incremental_patch(
                mapped.bytes(), &prev_slots, changed.as_slice(), alloc, runner,
            ).map_err(|error| box_err(ExportCliError::Export(error), heap))? {
                IncrementalPatchResult::Patched(batch) => ExecutablePatch::Overflow(batch),
                IncrementalPatchResult::RequiresFullLink(reason) => {
                    return Ok(IncrementalPatchAttempt::NeedFullLink { reason: DeltaSkipNote::Refused(reason) });
                }
            }
        }
        Err(RelinkRequired::PatchWrite(error)) => return Err(box_err(ExportCliError::Export(error), heap)),
        Err(reason) => return Ok(relink(reason)),
    };
    if changed.is_empty() {
        return unchanged();
    }
    let mut next_slots = prev_slots;
    // In-place writes need a durable marker for the original generation. A
    // cloned Mach-O image is published by rename and needs no marker.
    let clone_image = cfg!(target_os = "macos") && platform == Platform::MacosArm64;
    let in_place = if simulated { platform.is_linux() } else { !clone_image };
    let marker = if in_place {
        next_slots.set_commit_state(PatchCommitState::InProgress);
        let bytes = encode_slots(&next_slots, err_frame, heap)?;
        next_slots.set_commit_state(PatchCommitState::Clean);
        Some(bytes)
    } else {
        None
    };
    // Validate all sidecar changes before publishing any executable writes. The
    // updated table stays private until the caller publishes its clean encoding.
    let exported = match &patch {
        ExecutablePatch::Fixed(ops) => {
            if let Err(reason) = ops.apply_slot_updates(&mut next_slots) {
                return Ok(relink(reason));
            }
            summarize(&next_slots)?
        }
        ExecutablePatch::Overflow(batch) => summarize(&batch.updated_slots)?,
    };
    let seal = || -> Result<(), CliError> {
        if let Some(bytes) = marker {
            publish_slot_table(cx, fs, slot_path, bytes.as_slice(), Durable::Yes, shared)
                .map_err(|e| e.into_cli_error(heap))?;
        }
        Ok(())
    };

    if simulated {
        let mut image = with alloc = alloc {
            let mut image = Scratch::with_capacity(mapped.bytes().len());
            image.extend_from_slice(mapped.bytes());
            image
        };
        drop(mapped);
        match &patch {
            ExecutablePatch::Fixed(ops) => {
                if let Err(reason) = ops.apply_to_slice(image.as_mut_slice()) {
                    return Ok(relink(reason));
                }
            }
            ExecutablePatch::Overflow(batch) => blaze_export::apply_patch_batch_to_slice(image.as_mut_slice(), batch)
                .map_err(|e| box_err(ExportCliError::Export(e), heap))?,
        }
        seal()?;
        let written = dir.reserve(cx, &path, Cast::<usize, u64>::widen(image_len), |buf| {
            buf.copy_from_slice(image.as_slice());
            Ok::<_, core::convert::Infallible>(Cast::<usize, u64>::widen(image_len))
        })
        .map_err(|e| box_err(ExportCliError::WriteOutput(e), heap))?;
        match written {
            Ok(()) => {}
            Err(never) => match never {},
        }
    } else {
        drop(mapped);
        #[cfg(any(
            target_os = "macos",
            all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
        ))]
        {
            let expected = next_slots.file_stamp();
            let flush = |writer: &PosixNativeSliceWriter<'_>| match &patch {
                ExecutablePatch::Fixed(ops) => {
                    for (offset, bytes) in ops.iter() {
                        writer.write_slice_at(offset, bytes)?;
                    }
                    Ok(())
                }
                ExecutablePatch::Overflow(batch) => blaze_export::flush_patch_batch_to_writer(writer, batch),
            };
            let patch_in_place = || -> Result<Option<FileStamp>, CliError> {
                let Some(fd) = open_executable_for_patch(output_path, Some(expected), shared)
                    .map_err(|e| e.into_cli_error(heap))? else {
                    return Ok(None);
                };
                seal()?;
                patch_opened_executable(cx, output_path, fd, false, flush, shared)
                    .map(Some)
                    .map_err(|e| e.into_cli_error(heap))
            };
            #[cfg(target_os = "macos")]
            let stamp = if clone_image {
                patch_cloned_executable(cx, output_path, expected, flush, shared)
                    .map_err(|e| e.into_cli_error(heap))?
            } else {
                match patch_in_place()? {
                    Some(stamp) => stamp,
                    None => return Ok(IncrementalPatchAttempt::NeedFullLink { reason: DeltaSkipNote::FileBusy }),
                }
            };
            #[cfg(target_os = "linux")]
            let stamp = match patch_in_place()? {
                Some(stamp) => stamp,
                None => return Ok(IncrementalPatchAttempt::NeedFullLink { reason: DeltaSkipNote::FileBusy }),
            };
            next_slots.set_file_stamp(stamp);
        }
    }
    let (mut link_times, patched_fns, relocated_fns, touched_pages) = match patch {
        ExecutablePatch::Fixed(ops) => (ExportLinkTimes::default(), ops.patched_functions(), 0, ops.rehashed_pages()),
        ExecutablePatch::Overflow(batch) => {
            let stamp = next_slots.file_stamp();
            next_slots = batch.updated_slots;
            next_slots.set_file_stamp(stamp);
            (batch.link_times, batch.patched_atoms, batch.relocated_atoms, batch.rehashed_pages)
        }
    };
    link_times.aot_in_place_patched_atoms = Cast::<usize, u64>::widen(patched_fns);
    #[cfg(any(
        target_os = "macos",
        all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
    ))]
    if !simulated {
        link_times.aot_io_backend = posix_slice_backend();
    }
    next_slots.set_commit_state(PatchCommitState::Clean);
    let encoded_slots = encode_slots(&next_slots, err_frame, heap)?;
    Ok(IncrementalPatchAttempt::Patched {
        exported,
        encoded_slots: Some(encoded_slots),
        link_times,
        patched_fns,
        relocated_fns,
        total_fns,
        touched_pages,
    })
}

/// Marks `output_path` executable (`0o755`) via safe `blaze_sys::posix` calls (`openat` + `fchmod`),
/// returning a `Send`-safe [`OutputIoWorkerError`].
#[cfg(unix)]
fn chmod_executable_send(output_path: &str, shared: SharedAlloc<'static>) -> Result<(), OutputIoWorkerError> {
    use blaze_sys::posix::io::{CWD, OpenFlags, openat};
    use blaze_sys::posix::proc::change_mode;

    let mut buf = [0; 4096];
    let path = syscall_path(output_path, &mut buf, shared)?;

    let fd = openat(CWD, path, OpenFlags::READ.with(OpenFlags::CLOSE_ON_EXEC), 0)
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
fn syscall_path<'b>(
    path: &str,
    buf: &'b mut [u8; 4096],
    shared: SharedAlloc<'static>,
) -> Result<blaze_sys::Path<'b>, OutputIoWorkerError> {
    let cstr = (|| {
        let bytes = path.as_bytes();
        buf.get_mut(..bytes.len())?.copy_from_slice(bytes);
        *buf.get_mut(bytes.len())? = 0;
        core::ffi::CStr::from_bytes_with_nul(buf.get(..=bytes.len())?).ok()
    })().ok_or_else(|| OutputIoWorkerError::BadOutputPath {
        path: String::from_str_in(path, shared),
        why: OutputPathIssue::ContainsNulOrTooLong,
    })?;
    Ok(blaze_sys::Path::new(cstr))
}

#[cfg(unix)]
fn executable_io(path: &str, what: &'static str, errno: blaze_sys::Errno, shared: SharedAlloc<'static>) -> OutputIoWorkerError {
    OutputIoWorkerError::ExecutableIo { path: String::from_str_in(path, shared), what, errno }
}

#[cfg(any(
    target_os = "macos",
    all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
))]
fn file_stamp(stat: blaze_sys::posix::proc::stat) -> FileStamp {
    FileStamp {
        #[cfg(target_os = "linux")]
        dev: stat.st_dev,
        #[cfg(target_os = "macos")]
        dev: u64::from_ne_bytes(i64::from(stat.st_dev).to_ne_bytes()),
        ino: stat.st_ino,
        len: u64::from_ne_bytes(stat.st_size.to_ne_bytes()),
        mtime: stat.st_mtime,
        mtime_nsec: stat.st_mtime_nsec,
        ctime: stat.st_ctime,
        ctime_nsec: stat.st_ctime_nsec,
    }
}

#[cfg(any(
    target_os = "macos",
    all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
))]
fn executable_stamp(path: &str, shared: SharedAlloc<'static>) -> Result<FileStamp, OutputIoWorkerError> {
    use blaze_sys::posix::{io::CWD, proc::stat_at};

    let mut buf = [0; 4096];
    let sys_path = syscall_path(path, &mut buf, shared)?;
    stat_at(CWD, sys_path, 0).map(file_stamp)
        .map_err(|errno| executable_io(path, "stat executable", errno, shared))
}

#[cfg(any(
    target_os = "macos",
    all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
))]
fn open_executable_for_patch(
    path: &str,
    expected: Option<FileStamp>,
    shared: SharedAlloc<'static>,
) -> Result<Option<blaze_sys::posix::io::OwnedFd>, OutputIoWorkerError> {
    use blaze_sys::posix::io::{CWD, OpenFlags, openat};
    use blaze_sys::posix::proc::stat_fd;

    let error = |what, errno| executable_io(path, what, errno, shared);
    let mut buf = [0; 4096];
    let sys_path = syscall_path(path, &mut buf, shared)?;
    let flags = OpenFlags::READ_WRITE.with(OpenFlags::CLOSE_ON_EXEC).with(OpenFlags::NO_FOLLOW);
    let fd = match openat(CWD, sys_path, flags, 0) {
        Ok(fd) => fd,
        Err(blaze_sys::Errno::TxtBsy) => return Ok(None),
        Err(errno) => return Err(error("open executable for patch", errno)),
    };
    if let Some(expected) = expected {
        let actual = stat_fd(fd.fd()).map(file_stamp).map_err(|errno| error("stat executable before patch", errno))?;
        if actual != expected {
            return Err(error("executable changed before patch", blaze_sys::Errno::Stale));
        }
    }
    Ok(Some(fd))
}

#[cfg(any(
    target_os = "macos",
    all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
))]
fn patch_opened_executable(
    cx: &Cx,
    path: &str,
    fd: blaze_sys::posix::io::OwnedFd,
    mark_executable: bool,
    flush: impl FnOnce(&PosixNativeSliceWriter<'_>) -> Result<(), OutputIoWorkerError>,
    shared: SharedAlloc<'static>,
) -> Result<FileStamp, OutputIoWorkerError> {
    use blaze_sys::posix::io::close;
    use blaze_sys::posix::proc::{change_mode, stat_fd};

    let error = |what, errno| executable_io(path, what, errno, shared);
    let sink = HostSliceOutputSink { cx, output_path: path, shared, stamp: FileStamp::default() };
    let mut writer = PosixNativeSliceWriter::new(&fd, &sink, None)?;
    flush(&writer)?;
    if mark_executable {
        change_mode(fd.fd(), 0o755).map_err(|errno| error("mark staged executable", errno))?;
    }
    writer.sync_full()?;
    drop(writer);
    let stamp = stat_fd(fd.fd()).map(file_stamp).map_err(|errno| error("stat patched executable", errno))?;
    close(fd).map_err(|errno| error("close patched executable", errno))?;
    Ok(stamp)
}

#[cfg(target_os = "macos")]
fn patch_executable(
    cx: &Cx,
    path: &str,
    expected: Option<FileStamp>,
    flush: impl FnOnce(&PosixNativeSliceWriter<'_>) -> Result<(), OutputIoWorkerError>,
    shared: SharedAlloc<'static>,
) -> Result<FileStamp, OutputIoWorkerError> {
    let Some(fd) = open_executable_for_patch(path, expected, shared)? else {
        return Err(executable_io(path, "open executable for patch", blaze_sys::Errno::TxtBsy, shared));
    };
    patch_opened_executable(cx, path, fd, expected.is_none(), flush, shared)
}

#[cfg(target_os = "macos")]
fn patch_cloned_executable(
    cx: &Cx,
    output: &str,
    expected: FileStamp,
    flush: impl FnOnce(&PosixNativeSliceWriter<'_>) -> Result<(), OutputIoWorkerError>,
    shared: SharedAlloc<'static>,
) -> Result<FileStamp, OutputIoWorkerError> {
    use core::fmt::Write as _;
    use core::sync::atomic::{AtomicU64, Ordering};
    use blaze_sys::posix::io::CWD;
    use blaze_sys::posix::proc::{Unlink, clone_file, rename_at, unlink_at};

    static STAGE_SEQ: AtomicU64 = AtomicU64::new(0);
    let pid = blaze_sys::posix::thread::getpid();
    let seq = STAGE_SEQ.fetch_add(1, Ordering::Relaxed);
    let mut staged = String::new_in(shared);
    write!(staged, "{output}.blaze-patch.{pid}.{seq}")
        .map_err(|_| executable_io(output, "format executable staging path", blaze_sys::Errno::Inval, shared))?;
    let staged = staged.as_str();
    let mut src_buf = [0; 4096];
    let mut dst_buf = [0; 4096];
    let src = syscall_path(output, &mut src_buf, shared)?;
    let dst = syscall_path(staged, &mut dst_buf, shared)?;
    if executable_stamp(output, shared)? != expected {
        return Err(executable_io(output, "executable changed before clone", blaze_sys::Errno::Stale, shared));
    }
    clone_file(src, dst).map_err(|errno| executable_io(output, "clone executable for patch", errno, shared))?;
    let result = (|| {
        let staged_stamp = patch_executable(cx, staged, None, flush, shared)?;
        if executable_stamp(output, shared)? != expected {
            return Err(executable_io(output, "executable changed before rename", blaze_sys::Errno::Stale, shared));
        }
        rename_at(CWD, dst, CWD, src).map_err(|errno| executable_io(output, "publish patched executable", errno, shared))?;
        Ok(staged_stamp)
    })();
    if result.is_err() {
        if let Err(why) = unlink_at(CWD, dst, Unlink::File) {
            bstd::error::ignored(why, super::error::Ignore::StageCleanup);
        }
    }
    let staged_stamp = result?;
    // Rename consumed the staging name and can update ctime.
    let stamp = executable_stamp(output, shared)?;
    if stamp.dev != staged_stamp.dev || stamp.ino != staged_stamp.ino {
        return Err(executable_io(output, "executable changed after rename", blaze_sys::Errno::Stale, shared));
    }
    Ok(stamp)
}

/// Summary of one `blaze patch` `BZOV01` overlay emission.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct EmittedOverlay {
    pub(crate) dirty_fns: usize,
    pub(crate) total_fns: usize,
    pub(crate) activated_got_stubs: usize,
    pub(crate) in_slot_without_stub: usize,
    pub(crate) overlay_bytes: usize,
}

/// Compiles dirty functions from `program_in` into a `BZOV01` GOT-overlay against
/// `target_bin` + `slots_path`, optionally activating GOT trampoline stubs in `target_bin` for
/// any dirty function that is still in-slot (`at == home_at`), and atomically writes `overlay_out`.
#[inline(never)]
#[expect(clippy::too_many_arguments, reason = "overlay emitter joins fs, target binary, sidecar, output path, ProgramIn, and allocators")]
pub(super) fn emit_bzov01_overlay_for_program(
    cx: &Cx,
    fs: &Fs,
    workers: core::num::NonZeroU32,
    platform: Platform,
    target_bin: &str,
    slots_path: &str,
    overlay_out: &str,
    activate_got: bool,
    program_in: &RecordsProgramIn<'_>,
    link_began: bstd::clock::Instant,
    phases: &Phases,
    frame: &Frame,
    heap: &'static blaze_own::Heap,
) -> Result<EmittedOverlay, CliError> {
    let alloc = heap.alloc();
    let shared = heap.shared();
    let decode_err = |what: &'static str, msg: core::fmt::Arguments<'_>| -> CliError {
        box_err(
            ExportCliError::Decode {
                symbol: [0; 32],
                what,
                shown: owned_fmt(msg, frame, alloc),
            },
            heap,
        )
    };

    let overlay_path = overlay_out.trim_start_matches("./");
    if overlay_path == target_bin.trim_start_matches("./") || overlay_path == slots_path.trim_start_matches("./") {
        return Err(CliError::Usage(
            "`--overlay-out` must not point to the target executable or its `.blaze-slots` sidecar",
        ));
    }

    let slot_raw = read_slot_table_shared(cx, fs, slots_path, shared)
        .map_err(|e| e.into_cli_error(heap))?
        .ok_or_else(|| {
            decode_err(
                "BZOV01 baseline sidecar",
                format_args!(
                    "missing baseline slot sidecar `{slots_path}` (build `{target_bin}` with `--aot-experimental` or `--aot-experimental --release --incremental-link`)"
                ),
            )
        })?;
    let mut slots = SlotTable::decode(slot_raw.as_slice(), alloc)
        .map_err(|err| decode_err("BLZSLT01 sidecar decode", format_args!("{err}")))?;
    drop(slot_raw);

    if slots.commit_state() == PatchCommitState::InProgress {
        return Err(decode_err(
            "BLZSLT01 commit state",
            format_args!("baseline `{slots_path}` records an interrupted patch commit; rebuild `{target_bin}` cleanly"),
        ));
    }
    if slots.platform() != platform {
        return Err(decode_err(
            "BLZSLT01 platform",
            format_args!(
                "baseline `{target_bin}` platform {:?} does not match current target {platform:?}",
                slots.platform()
            ),
        ));
    }
    if !slots.is_incremental_padded() || slots.fn_got_at() == 0 {
        return Err(decode_err(
            "BLZSLT01 incremental layout",
            format_args!(
                "baseline `{target_bin}` was built compact without GOT slots; rebuild with `--aot-experimental` or `--aot-experimental --release --incremental-link`"
            ),
        ));
    }
    if !slots.has_full_meta() {
        return Err(decode_err(
            "BLZSLT01 metadata",
            format_args!("baseline `{slots_path}` lacks per-slot metadata"),
        ));
    }

    let total_fns = program_in.functions.len();
    let changed = with alloc = alloc {
        scan_delta_changed_functions(program_in.functions, &slots)
    }
    .map_err(|note| decode_err("BZOV01 dirty function scan", format_args!("{note}")))?;

    // Strict ABI-hash verification for every dirty function BEFORE activating any stubs or writing.
    let mut overlay_entries = with alloc = alloc { Scratch::with_capacity(changed.len()) };
    let mut need_activation = with alloc = alloc { Scratch::new() };
    for &(symbol, record) in changed.as_slice() {
        let slot = slots.slot_of(symbol).ok_or_else(|| {
            decode_err("BZOV01 symbol lookup", format_args!("function {symbol} absent from `{slots_path}`"))
        })?;
        let abi_hash = blaze_export::compute_record_abi_hash(symbol, record, None);
        if abi_hash != slot.abi_hash {
            return Err(decode_err(
                "BZOV01 ABI hash mismatch",
                format_args!(
                    "function {symbol} ABI hash changed relative to `{target_bin}`; a full relink is required"
                ),
            ));
        }
        with alloc = alloc {
            overlay_entries.push(blaze_export::OverlayEntryIn {
                symbol,
                expected_abi_hash: abi_hash,
                record,
            });
            if slot.at == slot.home_at {
                need_activation.push(blaze_export::PatchEdit { symbol, record, abi_hash });
            }
        }
    }

    // Check existing aliases before GOT activation can replace the executable
    // or its sidecar. Relative and absolute names can designate the same file.
    ensure_output_parent_dir(cx, fs, overlay_out, heap)?;
    let stamp = |name: &str| {
        let (dir, path) = output_location(cx, fs, name, shared).map_err(|e| e.into_cli_error(heap))?;
        dir.stat(cx, &path)
            .map(|meta| meta.map(|m| m.stamp))
            .map_err(|e| OutputIoWorkerError::ReadOutput(e).into_cli_error(heap))
    };
    if let Some(output) = stamp(overlay_out)? {
        for protected in [target_bin, slots_path] {
            if let Some(input) = stamp(protected)? {
                if output.ino != 0 && output.ino == input.ino && output.dev == input.dev {
                    return Err(CliError::Usage(
                        "`--overlay-out` aliases the target executable or its `.blaze-slots` sidecar",
                    ));
                }
            }
        }
    }

    let mut activated_got_stubs = 0usize;
    let mut in_slot_without_stub = need_activation.len();
    if activate_got && !need_activation.is_empty() {
        #[cfg(not(unix))]
        if !cx.is_simulated() {
            return Err(CliError::Usage("native GOT stub activation requires a Unix host"));
        }
        let runner = CliExportRunner {
            cx,
            workers,
            shared,
            phases,
            began: link_began,
            progress: None,
        };
        #[cfg(unix)]
        let _output_lock = if cx.is_simulated() {
            None
        } else {
            Some(OutputLock::acquire(slots_path, shared).map_err(|err| err.into_cli_error(heap))?)
        };
        let (dir, path) = output_location(cx, fs, target_bin, shared)
            .map_err(|e| e.into_cli_error(heap))?;
        let mapped = dir
            .map_read(cx, &path)
            .map_err(|e| OutputIoWorkerError::ReadOutput(e).into_cli_error(heap))?;
        let mut batch = match blaze_export::plan_records_par_activate_got_stubs(
            mapped.bytes(),
            &slots,
            need_activation.as_slice(),
            alloc,
            &runner,
        )
        .map_err(|e| box_err(ExportCliError::Export(e), heap))?
        {
            IncrementalPatchResult::Patched(batch) => batch,
            IncrementalPatchResult::RequiresFullLink(reason) => {
                return Err(decode_err(
                    "BZOV01 GOT stub activation",
                    format_args!("cannot activate GOT stubs in `{target_bin}`: {reason}"),
                ));
            }
        };
        if cx.is_simulated() {
            let mut image = with alloc = alloc {
                let mut image = Scratch::with_capacity(mapped.bytes().len());
                image.extend_from_slice(mapped.bytes());
                image
            };
            drop(mapped);
            blaze_export::apply_patch_batch_to_slice(image.as_mut_slice(), &batch)
                .map_err(|e| box_err(ExportCliError::Export(e), heap))?;
            let written = dir
                .reserve(cx, &path, Cast::<usize, u64>::widen(image.len()), |buf| {
                    buf.copy_from_slice(image.as_slice());
                    Ok::<_, core::convert::Infallible>(Cast::<usize, u64>::widen(image.len()))
                })
                .map_err(|e| box_err(ExportCliError::WriteOutput(e), heap))?;
            match written {
                Ok(()) => {}
                Err(never) => match never {},
            }
        } else {
            drop(mapped);
            #[cfg(any(
                target_os = "macos",
                all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
            ))]
            {
                let expected = batch.updated_slots.file_stamp();
                let flush = |writer: &PosixNativeSliceWriter<'_>| blaze_export::flush_patch_batch_to_writer(writer, &batch);
                let stamp = {
                    #[cfg(target_os = "macos")]
                    {
                        if platform == Platform::MacosArm64 {
                            patch_cloned_executable(cx, target_bin, expected, flush, shared)
                                .map_err(|e| e.into_cli_error(heap))?
                        } else {
                            let Some(fd) = open_executable_for_patch(target_bin, Some(expected), shared)
                                .map_err(|e| e.into_cli_error(heap))?
                            else {
                                return Err(decode_err(
                                    "BZOV01 GOT stub activation",
                                    format_args!("`{target_bin}` is currently running (ETXTBSY); stop it or pass --no-activate-got"),
                                ));
                            };
                            let mut in_progress = slots.clone_in(alloc);
                            in_progress.set_commit_state(PatchCommitState::InProgress);
                            let sealed_bytes = encode_slots(&in_progress, frame, heap)?;
                            publish_slot_table(cx, fs, slots_path, sealed_bytes.as_slice(), Durable::Yes, shared)
                                .map_err(|e| e.into_cli_error(heap))?;
                            patch_opened_executable(cx, target_bin, fd, false, flush, shared)
                                .map_err(|e| e.into_cli_error(heap))?
                        }
                    }
                    #[cfg(target_os = "linux")]
                    {
                        let Some(fd) = open_executable_for_patch(target_bin, Some(expected), shared)
                            .map_err(|e| e.into_cli_error(heap))?
                        else {
                            return Err(decode_err(
                                "BZOV01 GOT stub activation",
                                format_args!("`{target_bin}` is currently running (ETXTBSY); stop it or pass --no-activate-got"),
                            ));
                        };
                        let mut in_progress = slots.clone_in(alloc);
                        in_progress.set_commit_state(PatchCommitState::InProgress);
                        let sealed_bytes = encode_slots(&in_progress, frame, heap)?;
                        publish_slot_table(cx, fs, slots_path, sealed_bytes.as_slice(), Durable::Yes, shared)
                            .map_err(|e| e.into_cli_error(heap))?;
                        patch_opened_executable(cx, target_bin, fd, false, flush, shared)
                            .map_err(|e| e.into_cli_error(heap))?
                    }
                };
                batch.updated_slots.set_file_stamp(stamp);
            }
        }
        batch.updated_slots.set_commit_state(PatchCommitState::Clean);
        let updated_slots_bytes = encode_slots(&batch.updated_slots, frame, heap)?;
        publish_slot_table(cx, fs, slots_path, updated_slots_bytes.as_slice(), Durable::Yes, shared)
            .map_err(|e| e.into_cli_error(heap))?;
        activated_got_stubs = batch.relocated_atoms;
        in_slot_without_stub = 0;
        slots = batch.updated_slots;
    }

    let overlay_bytes = with alloc = alloc {
        blaze_export::encode_overlay(platform, slots.binary_uuid(), slots.generation(), overlay_entries.as_slice())
    }
    .map_err(|err| decode_err("BZOV01 overlay encode", format_args!("{err}")))?;
    let overlay_bytes = blaze_ladder::Covariant::new(overlay_bytes, alloc);
    publish_slot_table(cx, fs, overlay_out, overlay_bytes.as_slice(), Durable::No, shared)
        .map_err(|e| e.into_cli_error(heap))?;

    Ok(EmittedOverlay {
        dirty_fns: overlay_entries.len(),
        total_fns,
        activated_got_stubs,
        in_slot_without_stub,
        overlay_bytes: overlay_bytes.len(),
    })
}
