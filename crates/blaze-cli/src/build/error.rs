//! Typed errors, explicit error-drop reasons, and owned error-formatting helpers for `blaze build`.

use core::fmt;

use blaze_export::ExportError;
use blaze_own::{Alloc, Box, SharedAlloc, String};
use blaze_own::cap::String as CapString;
use blaze_text::{Show, Writes as _};

use crate::guarded::{Guarded, format_scratch, guard};
use blaze_typeck::ItemKey;
use bstd::fs::{FsError, HomeError};
use bstd::mem::Frame;
use bstd::path::PathError;

use crate::run_ids::NotRunnable;
use crate::{CliError, run_names};

/// Why engine_export.rs drops an error on purpose ([`bstd::error::ignored`]): one variant per reason.
#[derive(Clone, Copy)]
pub(super) enum Ignore {
    /// A worker's message could not be sent because the dispatcher closed the done channel: it
    /// ended first (the export already returned its result or its error), so no one waits for it.
    DispatcherEnded,
    /// A worker's send was stopped by the command's cancellation: the dispatcher's own
    /// `cx.check()` ends its wait on the same stop, so it does not wait for this message.
    CommandStopped,
    /// A worker's failure found while ending a run that already returned an error: the first
    /// error is the one the export stops with.
    AfterFailure,
    StageCleanup,
    /// Keeping the program's root failed, and the export stops with that error; the toolchain
    /// root's own failure in the same checkpoint is the second one.
    AfterRootFailure,
    /// A worker's result could not be handed in time; the worker sends
    /// `ExportFromWorker::HandStopped` instead, which fails the export naming the row.
    HandStoppedTold,
    /// A proc-macro runner answer that was not taken: the caller fails the export with the stop
    /// (or, for a closed channel, the invariant panics).
    ProcsAnswerNotTaken,
    /// The error borrows the export's frame or crate list (`NativeError<'r>`), which the
    /// command's error outlives: its words are the refusal returned.
    KeptAsWords,
    /// A read-only LTO cache lookup failed.
    SnapshotProbe,
    /// A non-`Send` error inside an overlapped prefetch worker whose exact typed error is
    /// recomputed on the coordinator thread upon join.
    RecomputeOnCoordinator,
}

impl bstd::error::Why for Ignore {
    fn id(self) -> &'static str {
        match self {
            Ignore::DispatcherEnded => "dispatcher-ended: the done channel was closed by the dispatcher, which ended first; no one waits for the message",
            Ignore::CommandStopped => "command-stopped: the command was cancelled; the dispatcher's own cx.check ends its wait on the same stop",
            Ignore::AfterFailure => "after-failure: a worker's failure found while ending an export that already stopped with an error; the first error is returned",
            Ignore::StageCleanup => "stage-cleanup: return the executable publication failure if removing the staging file also failed",
            Ignore::AfterRootFailure => "after-root-failure: keeping the program root failed and the export stops with it; the toolchain root's failure in the same checkpoint is the second",
            Ignore::HandStoppedTold => "hand-stopped-told: a worker's result was not taken in time; the worker sends HandStopped instead, which fails the export naming the row",
            Ignore::ProcsAnswerNotTaken => "procs-answer-not-taken: the proc-macro runner answer was not taken; the stop it returns fails the export",
            Ignore::KeptAsWords => "kept-as-words: the export's refusal holds the error's words, which are returned: the error borrows the export's frame or crate list (`NativeError<'r>`) and the command's error outlives both",
            Ignore::SnapshotProbe => "snapshot-probe: read-only LTO cache lookup failed",
            Ignore::RecomputeOnCoordinator => "recompute-on-coordinator: non-Send prefetch worker error is discarded here and recomputed verbatim on the coordinator thread",
        }
    }
}

/// Why `blaze export` stopped before writing a valid executable, naming the thing (rule 19).
#[derive(Debug)]
pub enum ExportCliError {
    /// The requested target triple's object format is not yet wired in `blaze-export`.
    UnsupportedTarget { triple: &'static str, format: &'static str },
    /// The requested target triple's codegen backend is not yet wired in `blaze build`.
    UnsupportedTargetCodegen { triple: &'static str, abi: &'static str },
    /// Could not reserve the export scratch frame.
    Frame,
    /// The target package's completeness check failed before linking.
    Completeness { shown: ErrorText },
    /// Native C image layout or export resolution failed.
    Native { shown: ErrorText },
    /// Building the code builder configuration failed.
    Builder(crate::run_parent::ParentError),
    /// Computing the program's entry roots failed.
    Roots { shown: ErrorText },
    /// A reached workspace body did not check clean (the call/reachability gate, D151).
    NotChecked {
        krate: ErrorText,
        function: ItemKey,
        symbol: [u8; 32],
        row: usize,
        reached: usize,
        compiled: usize,
        cached: usize,
        why: NotRunnable,
    },
    /// Stepping an instance/static/TLS row in the reachability walk failed.
    Walk { symbol: [u8; 32], shown: ErrorText },
    /// One or more reached symbols failed or panicked during a `FailurePolicy::KeepGoing` sweep
    /// (full deduplicated crash report already emitted on `stderr`).
    WalkFailures {
        total: usize,
        unique_signatures: usize,
        policy: crate::code_pool::FailurePolicy,
    },
    /// One or more reached functions emitted unbuilt stubs (stubs are always refused).
    UnbuiltStubs { count: usize },
    /// An export worker could not construct its names records.
    WorkerNames { worker: usize, why: run_names::NamesInError },
    /// Cancellation or deadline expiry interrupted parallel assembly.
    AssembleStopped { worker: usize, stopped: bstd::Stopped },
    /// The parallel assembly order or its results did not cover each input exactly once.
    AssembleRow { row: usize, what: &'static str },
    /// Parallel code worker `worker`'s epoch frame could not be reserved: as `WorkerNames`.
    WorkerFrame { worker: usize, why: bstd::mem::MemError },
    /// Parallel code worker `worker`'s result for walk row `row` was not taken by the dispatcher
    /// within `EXPORT_HAND_WAIT` (`stopped`): the row has no result, so the export stops.
    WorkerHand { worker: usize, row: usize, stopped: bstd::Stopped },
    /// The proc-macro runner answer for code worker `worker` was not taken within
    /// `EXPORT_HAND_WAIT` (`stopped`): the worker's wait ends and its names records fail.
    ProcsAnswer { worker: usize, stopped: bstd::Stopped },
    /// Whole-program cross-function LIR inlining and LTO emission failed.
    Lto { shown: ErrorText },
    /// The local LTO cache's store refused (the first fault of the run, [`LtoCacheFault`]).
    LtoCache(LtoCacheFault),
    /// Making a special record (TLS getter or ender) failed.
    Special { what: &'static str, shown: ErrorText },
    /// Reading a code or datum entry from the store failed.
    Store { symbol: [u8; 32], shown: ErrorText },
    /// The store refused the read of the post-LTO record of `symbol` (`LtoCached` row).
    StoreRead { symbol: [u8; 32], why: blaze_cas::plain::LentError },
    /// Loading or saving the export's verified-body cache failed (`at`: `load` or `save`).
    VerifiedCache { at: &'static str, why: crate::test_cache::CacheError },
    /// A code or datum entry was missing from the store right after stepping.
    MissingEntry { symbol: [u8; 32] },
    /// Decoding a code entry, code record, or datum record failed.
    Decode { symbol: [u8; 32], what: &'static str, shown: ErrorText },
    /// Resolving an item-relative source position row failed.
    Position { symbol: [u8; 32], shown: ErrorText },
    /// Materializing a position-free code record failed.
    Materialize { symbol: [u8; 32], shown: ErrorText },
    /// `blaze_export::export` refused the program.
    Export(ExportError),
    /// Decoding or validating a `mode=jit-exec` manifest failed.
    JitManifest { shown: ErrorText },
    /// Preparing or patching the JIT-on-call launcher executable failed.
    JitLauncher { shown: ErrorText },
    BundleRecord { symbol: [u8; 32], why: crate::run_parent::ParentError },
    BundleImage(crate::boot_image::BootImageError),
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
    BadOutputPath { path: ErrorText, why: OutputPathIssue },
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
    Chmod { path: ErrorText, errno: blaze_sys::Errno },
    /// Build interrupted by `SIGINT` or `SIGTERM`.
    Interrupted(bstd::procs::By),
}

/// Why the local LTO cache (`HomeLtoCache`) stopped: its first store fault, kept and returned
/// after the LTO pass, each naming the key and the store's own error.
#[derive(Debug)]
pub(crate) enum LtoCacheFault {
    /// The record under `key` is not a code record.
    Tag { key: [u8; 32], tag: blaze_keyed::kind::Tag },
    /// The store refused the read of `key`.
    Read { key: [u8; 32], why: ErrorText },
    /// The store refused to commit the cache's arena.
    Commit { why: ErrorText },
    /// The store refused the write of `key`.
    Write { key: [u8; 32], why: ErrorText },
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

pub(super) struct Hex<'a>(pub(super) &'a [u8; 32]);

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
            ExportCliError::UnsupportedTarget { triple, format } => {
                f.write_str("blaze build: standalone native executable export is not yet supported for `")?;
                f.write_str(triple)?;
                f.write_str("` (format `")?;
                f.write_str(format)?;
                f.write_str("`; currently Mach-O arm64 and ELF64 arm64/x86_64 are wired in blaze-export) (build/mod.rs)")
            }
            ExportCliError::UnsupportedTargetCodegen { triple, abi } => {
                f.write_str("blaze build: AOT codegen is not yet wired for `")?;
                f.write_str(triple)?;
                f.write_str("` (ABI `")?;
                f.write_str(abi)?;
                f.write_str("`; currently AArch64 Darwin/Linux codegen is wired) (build/mod.rs)")
            }
            ExportCliError::Frame => f.write_str("blaze build: could not reserve the build scratch frame (engine_export.rs)"),
            ExportCliError::Completeness { shown } => {
                f.write_str("blaze build: target completeness check failed: ")?;
                f.write_str(shown.as_str())
            }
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
            ExportCliError::WalkFailures { total, unique_signatures, policy } => write!(
                f,
                "blaze build: {total} symbol(s) failed/panicked across {unique_signatures} unique signature(s) (on-failure={})",
                policy.as_str()
            ),
            ExportCliError::UnbuiltStubs { count } => write!(f, "blaze build: refused {count} unbuilt stub(s)"),
            ExportCliError::WorkerNames { worker, why } => write!(f, "blaze build: export worker {worker} could not build names records: {why}"),
            ExportCliError::AssembleStopped { worker, stopped } => write!(f, "blaze build: assembly worker {worker} stopped: {stopped}"),
            ExportCliError::AssembleRow { row, what } => write!(f, "blaze build: parallel assembly: {what} at index {row}"),
            ExportCliError::WorkerFrame { worker, why } => write!(f, "blaze build: code worker {worker} could not reserve its frame, so it compiles nothing: {why} (engine_export.rs `run_export_code_worker`)"),
            ExportCliError::WorkerHand { worker, row, stopped } => write!(f, "blaze build: code worker {worker}'s result for walk row {row} was not taken by the dispatcher: {stopped} (engine_export.rs `run_export_worker_epoch`)"),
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
            ExportCliError::BundleRecord { symbol, why } => write!(
                f, "{}", blaze_text::adapt::Shown(blaze_text::show_with(|out| {
                    use blaze_text::adapt::PutDisplay as _;
                    out.str("blaze build: JIT bundle: preparing ").hex_bytes(symbol).str(": ").put_display(why);
                }))
            ),
            ExportCliError::BundleImage(why) => write!(
                f, "{}", blaze_text::adapt::Shown(blaze_text::show_with(|out| {
                    use blaze_text::adapt::PutDisplay as _;
                    out.str("blaze build: JIT bundle: building BZEX01: ").put_display(why);
                }))
            ),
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
            ExportCliError::Interrupted(by) => write!(f, "blaze build: interrupted by {}", by.name()),
        }
    }
}

impl core::error::Error for ExportCliError {}

pub struct ErrorText(Guarded<'static, CapString>);

impl ErrorText {
    pub(super) fn show(what: impl Show, frame: &Frame, alloc: Alloc<'static>) -> Self {
        let mut text = String::new_in(frame);
        what.show(&mut text);
        owned_str(text.as_str(), alloc)
    }

    pub(super) fn format(args: fmt::Arguments<'_>, alloc: Alloc<'static>) -> Self {
        Self(format_scratch(alloc, args))
    }

    pub(super) fn as_str(&self) -> &str {
        self.0.0.as_str()
    }
}

impl fmt::Display for ErrorText {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self.as_str(), f)
    }
}

impl fmt::Debug for ErrorText {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_str(), f)
    }
}

pub(super) fn owned_str(text: &str, alloc: Alloc<'static>) -> ErrorText {
    with alloc = alloc { ErrorText(guard(CapString::from_str(text), alloc)) }
}

pub(crate) fn owned_fmt(args: fmt::Arguments<'_>, _frame: &Frame, alloc: Alloc<'static>) -> ErrorText {
    ErrorText::format(args, alloc)
}

pub(super) fn box_err(error: ExportCliError, heap: &'static blaze_own::Heap) -> CliError {
    CliError::Export(Box::new_in(error, heap.alloc()))
}

pub(super) fn export_err_string(why: fmt::Arguments<'_>, alloc: SharedAlloc<'static>) -> String<SharedAlloc<'static>> {
    use core::fmt::Write as _;
    let mut s = String::new_in(alloc);
    if s.write_fmt(why).is_err() {
        s.push_str(" [export error formatting failed]");
    }
    s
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
