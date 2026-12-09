//! Batched workspace source & manifest I/O over [`bstd::io::bulk`] (`FixedSlabPool` +
//! `BulkReader` + `SealedRoMap`) with process-wide [`BulkStats`] telemetry.
//!
//! - On real native Unix worlds (`Dir::native_bulk_anchor` is `Some`), allocates ONE 2 MiB-aligned
//!   reusable [`FixedSlabPool`] (16 × 256 KiB = 4 MiB) per [`WorkspaceSourceLoader`] and submits
//!   batched reads through [`AnchoredBulkReader`] (linked `OPENAT -> READ_FIXED -> CLOSE` SQEs on
//!   Linux; positioned `pread` into aligned slabs on macOS). Oversized mutable workspace files
//!   (> 256 KiB, up to the caller's cap) are read via `Dir::stat` + `Dir::read_all` after checking
//!   size so a concurrent editor truncation can never trigger `SIGBUS`.
//! - On simulated worlds (`cx.is_simulated()`) or targets without a pinned directory anchor,
//!   reads deterministically through `bstd::fs::Dir` (chosen once up front at loader creation).
//! - Installed/immutable host binaries (e.g., `blaze-launcher`) are read safely through
//!   [`read_host_file_chunked`] backed by a 2 MiB-aligned [`FixedSlabPool`] across Linux, macOS,
//!   and Windows (zero `mmap` aliasing UB, zero sequential 64 KiB read loops, zero `unsafe`).

use blaze_own::{AVec, Alloc, Vec as OwnVec};
use bstd::Cx;
use bstd::fs::{Dir, FsError, ReadWrite};
use bstd::io::bulk::{
    AtomicBulkStats, BulkError, BulkStats, FixedSlabPool, FixedSlabPoolOpts, SlabPolicy,
    read_host_file_chunked,
};
#[cfg(any(
    target_os = "macos",
    all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
))]
use bstd::io::bulk::{AnchoredBulkReader, BatchReadOutcome, BatchReadReq, BulkReader};
use bstd::mem::Bytes;
use bstd::path::Path;

use crate::launcher_stub::ReadFileError;

/// Fixed slot size (256 KiB) per file in a workspace batch read slab.
const SOURCE_SLAB_SLOT_BYTES: usize = 256 * 1024;
/// Number of concurrent fixed slots per workspace source loader (16 × 256 KiB = 4 MiB, aligned
/// to 2 × 2 MiB hugepages).
#[cfg(any(
    target_os = "macos",
    all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
))]
const SOURCE_SLAB_SLOTS: usize = 16;

/// Process-wide telemetry across all workspace bulk I/O calls.
static WORKSPACE_BULK_STATS: AtomicBulkStats = AtomicBulkStats::new();

/// Returns a snapshot of process-wide [`BulkStats`] (`fixed_reads`, `fixed_writes`,
/// `mmap_ro_maps`, `short_io_retries`).
pub(crate) fn workspace_bulk_stats() -> BulkStats {
    WORKSPACE_BULK_STATS.snapshot()
}

/// Records bulk I/O telemetry into the process-wide workspace counters.
#[inline]
pub(crate) fn record_bulk_stats(delta: BulkStats) {
    WORKSPACE_BULK_STATS.merge(delta);
}

#[cfg(any(
    target_os = "macos",
    all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
))]
struct NativeLoader {
    root: Dir<ReadWrite>,
    reader: AnchoredBulkReader,
    pool: FixedSlabPool,
    recorded_stats: BulkStats,
}

#[cfg(any(
    target_os = "macos",
    all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
))]
impl NativeLoader {
    fn prefix(&self) -> Option<&str> {
        self.root.name().name().map(blaze_core::FileName::as_str)
    }

    fn flush_stats(&mut self) {
        let now = self.reader.stats();
        let delta = BulkStats {
            fixed_reads: now.fixed_reads.saturating_sub(self.recorded_stats.fixed_reads),
            fixed_writes: now.fixed_writes.saturating_sub(self.recorded_stats.fixed_writes),
            mmap_ro_maps: now.mmap_ro_maps.saturating_sub(self.recorded_stats.mmap_ro_maps),
            short_io_retries: now
                .short_io_retries
                .saturating_sub(self.recorded_stats.short_io_retries),
        };
        record_bulk_stats(delta);
        self.recorded_stats = now;
    }
}

enum LoaderBackend {
    #[cfg(any(
        target_os = "macos",
        all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
    ))]
    Native(NativeLoader),
    Dir(Dir<ReadWrite>),
}

/// Reusable workspace batch source reader holding one 2 MiB-aligned [`FixedSlabPool`] across
/// all batches (zero per-file `mmap`/`munmap` churn).
pub(crate) struct WorkspaceSourceLoader {
    backend: LoaderBackend,
}

impl WorkspaceSourceLoader {
    /// Opens a reusable batch source loader anchored on `root`.
    ///
    /// Selects native zero-LCD bulk I/O once upfront when running on a real Unix OS world, and
    /// `bstd::fs::Dir` on simulated worlds or targets without a pinned root descriptor.
    pub(crate) fn open(cx: &Cx, root: &Dir<ReadWrite>) -> Self {
        #[cfg(any(
            target_os = "macos",
            all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
        ))]
        if !cx.is_simulated()
            && let Some(anchor) = root.native_bulk_anchor()
            && let Ok(reader) = anchor.open_reader()
            && let Ok(pool) = FixedSlabPool::try_new(FixedSlabPoolOpts {
                slot_bytes: SOURCE_SLAB_SLOT_BYTES,
                slot_count: SOURCE_SLAB_SLOTS,
                policy: SlabPolicy::HugePagePreferred,
            })
        {
            return Self {
                backend: LoaderBackend::Native(NativeLoader {
                    root: root.clone(),
                    reader,
                    pool,
                    recorded_stats: BulkStats::default(),
                }),
            };
        }
        let _ = cx;
        Self { backend: LoaderBackend::Dir(root.clone()) }
    }

    /// Reads one discovered source file as bytes. Large files go directly through the
    /// directory reader, so the fixed slab never reads a prefix it will have to discard.
    pub(crate) fn read_source_bytes(
        &mut self,
        cx: &Cx,
        path: &Path,
        len: u64,
        into: &mut Bytes<'_>,
    ) -> Result<usize, FsError> {
        match &mut self.backend {
            #[cfg(any(
                target_os = "macos",
                all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
            ))]
            LoaderBackend::Native(native) => {
                if len > native.pool.slot_bytes() as u64 {
                    return native.root.read_all(cx, path, into);
                }
                let mut joined = [0; 4096];
                let request = join_into_buf(native.prefix(), path.as_str(), &mut joined)
                    .ok_or_else(|| bulk_fs_error(BulkError::InvalidPath { index: 0 }, path.as_str()))?;
                let max_bytes = native.pool.slot_bytes();
                let result = native.reader.read_file_into_slot(request, 0, max_bytes, &mut native.pool);
                native.flush_stats();
                let got = result.map_err(|error| bulk_fs_error(error, path.as_str()))?;
                if got.truncated || got.bytes_read as u64 != len {
                    return Err(FsError { op: bstd::fs::FsOp::Read, path: native.root.name().clone(), kind: bstd::fs::FsKind::Moved { stated: len, read: got.bytes_read as u64 } });
                }
                let slot = native.pool.slot_slice(0).map_err(|error| bulk_fs_error(error, path.as_str()))?;
                into.try_extend(&slot[..got.bytes_read]).map_err(|error| FsError { op: bstd::fs::FsOp::Read, path: native.root.name().clone(), kind: bstd::fs::FsKind::Stopped(error) })?;
                Ok(got.bytes_read)
            }
            LoaderBackend::Dir(root) => {
                let _ = len;
                root.read_all(cx, path, into)
            }
        }
    }

    pub(crate) fn root_name(&self) -> &blaze_core::DirName {
        match &self.backend {
            #[cfg(any(
                target_os = "macos",
                all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
            ))]
            LoaderBackend::Native(native) => native.root.name(),
            LoaderBackend::Dir(root) => root.name(),
        }
    }

    /// Batch-reads UTF-8 files listed in `rel_paths` in exact input order, skipping absent,
    /// oversized (> `max_file_bytes`), or non-UTF-8 files (matching `query_command` &
    /// `pkg_selector` scan semantics) while stopping once `total_bytes >= max_total_bytes`.
    pub(crate) fn read_batch_utf8_lenient<W: bstd::error::Why>(
        &mut self,
        cx: &Cx,
        rel_paths: &[&str],
        max_file_bytes: usize,
        max_total_bytes: usize,
        total_bytes: &mut usize,
        read_buf: &mut Bytes<'_>,
        ignore: W,
        mut on_file: impl FnMut(usize, &str),
    ) {
        if rel_paths.is_empty() || *total_bytes >= max_total_bytes {
            return;
        }
        match &mut self.backend {
            #[cfg(any(
                target_os = "macos",
                all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
            ))]
            LoaderBackend::Native(native) => {
                read_native_batch_lenient(
                    cx,
                    native,
                    rel_paths,
                    max_file_bytes,
                    max_total_bytes,
                    total_bytes,
                    read_buf,
                    ignore,
                    &mut on_file,
                );
                native.flush_stats();
            }
            LoaderBackend::Dir(root) => {
                read_dir_slice_lenient(
                    cx,
                    root,
                    0,
                    rel_paths,
                    max_file_bytes,
                    max_total_bytes,
                    total_bytes,
                    read_buf,
                    ignore,
                    &mut on_file,
                );
            }
        }
    }

    /// Batch-reads every file in `rel_paths` strictly (reporting the first OS/UTF-8/cap error),
    /// yielding each file's index and borrowed `&str` slice directly from the fixed slab.
    pub(crate) fn read_batch_utf8_strict(
        &mut self,
        cx: &Cx,
        rel_paths: &[Path],
        max_file_bytes: usize,
        read_buf: &mut Bytes<'_>,
        mut on_file: impl FnMut(usize, &str) -> Result<(), crate::CliError>,
    ) -> Result<(), crate::CliError> {
        if rel_paths.is_empty() {
            return Ok(());
        }
        match &mut self.backend {
            #[cfg(any(
                target_os = "macos",
                all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
            ))]
            LoaderBackend::Native(native) => {
                let res = read_native_batch_strict(
                    cx,
                    native,
                    rel_paths,
                    max_file_bytes,
                    read_buf,
                    &mut on_file,
                );
                native.flush_stats();
                res
            }
            LoaderBackend::Dir(root) => {
                for (idx, rel) in rel_paths.iter().enumerate() {
                    crate::check_cancelled()?;
                    read_strict_via_dir(cx, root, rel, max_file_bytes, read_buf)?;
                    let text = core::str::from_utf8(read_buf.as_slice()).map_err(|_| {
                        crate::CliError::Text {
                            what: "`blaze codemod`: `.rs` source file is not valid UTF-8",
                        }
                    })?;
                    on_file(idx, text)?;
                }
                Ok(())
            }
        }
    }
}

/// Bounded positioned read through `Dir::open_read` + `File::read_at` capped at
/// `cap.saturating_add(1)` bytes so a concurrently growing file can never trigger an unbounded
/// whole-file read or bypass `cap`. Returns `Ok(true)` when the file fits within `cap`.
fn read_bounded_via_dir(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    path: &Path,
    cap: usize,
    read_buf: &mut Bytes<'_>,
) -> Result<bool, bstd::fs::FsError> {
    let limit = cap.saturating_add(1);
    let file = root.open_read(cx, path)?;
    read_buf.clear();
    let mut offset = 0usize;
    while offset < limit {
        let want = limit.saturating_sub(offset);
        let n = file.read_at(cx, offset as u64, want, read_buf)?;
        if n == 0 {
            break;
        }
        offset = offset.saturating_add(n);
    }
    Ok(read_buf.as_slice().len() <= cap)
}

fn read_dir_slice_lenient<W: bstd::error::Why>(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    base_idx: usize,
    rel_paths: &[&str],
    max_file_bytes: usize,
    max_total_bytes: usize,
    total_bytes: &mut usize,
    read_buf: &mut Bytes<'_>,
    ignore: W,
    on_file: &mut impl FnMut(usize, &str),
) {
    for (local, &rel) in rel_paths.iter().enumerate() {
        if *total_bytes >= max_total_bytes {
            break;
        }
        let cap = max_total_bytes.saturating_sub(*total_bytes).min(max_file_bytes);
        if cap == 0 {
            break;
        }
        let Ok(path) = Path::new(rel) else {
            continue;
        };
        match read_bounded_via_dir(cx, root, &path, cap, read_buf) {
            Ok(true) => {
                if let Ok(text) = core::str::from_utf8(read_buf.as_slice()) {
                    *total_bytes = total_bytes.saturating_add(text.len());
                    on_file(base_idx.wrapping_add(local), text);
                }
            }
            Ok(false) => {}
            Err(err) => bstd::error::ignored(err, ignore),
        }
    }
}

fn read_strict_via_dir(
    cx: &Cx,
    root: &Dir<ReadWrite>,
    rel: &Path,
    max_file_bytes: usize,
    read_buf: &mut Bytes<'_>,
) -> Result<(), crate::CliError> {
    if !read_bounded_via_dir(cx, root, rel, max_file_bytes, read_buf)? {
        return Err(crate::CliError::UsageText(crate::format_usage_text(&format_args!(
            "`blaze codemod`: `{}` exceeds {max_file_bytes}-byte safety cap",
            rel.as_str()
        ))));
    }
    Ok(())
}

/// Validates `rel` via [`Path::new`] (refusing `..`, absolute paths, and NULs) and joins it with
/// an optional directory prefix into a stack buffer without allocating.
#[cfg(any(
    target_os = "macos",
    all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
))]
fn join_into_buf<'b>(prefix: Option<&str>, rel: &str, buf: &'b mut [u8; 4096]) -> Option<&'b [u8]> {
    let checked = Path::new(rel).ok()?;
    let rel_bytes = checked.as_str().as_bytes();
    if rel_bytes.is_empty() || rel_bytes.contains(&0) {
        return None;
    }
    match prefix {
        None | Some("") => {
            if rel_bytes.len() >= buf.len() {
                return None;
            }
            buf.get_mut(..rel_bytes.len())?.copy_from_slice(rel_bytes);
            buf.get(..rel_bytes.len())
        }
        Some(pre) => {
            let pre_bytes = pre.as_bytes();
            if pre_bytes.contains(&0) {
                return None;
            }
            let total = pre_bytes.len().checked_add(1)?.checked_add(rel_bytes.len())?;
            if total >= buf.len() {
                return None;
            }
            buf.get_mut(..pre_bytes.len())?.copy_from_slice(pre_bytes);
            *buf.get_mut(pre_bytes.len())? = b'/';
            buf.get_mut(pre_bytes.len() + 1..total)?.copy_from_slice(rel_bytes);
            buf.get(..total)
        }
    }
}

#[cfg(any(
    target_os = "macos",
    all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
))]
fn read_native_batch_lenient<W: bstd::error::Why>(
    cx: &Cx,
    native: &mut NativeLoader,
    rel_paths: &[&str],
    max_file_bytes: usize,
    max_total_bytes: usize,
    total_bytes: &mut usize,
    read_buf: &mut Bytes<'_>,
    ignore: W,
    on_file: &mut impl FnMut(usize, &str),
) {
    let slot_count = native.pool.slot_count().min(SOURCE_SLAB_SLOTS);
    let slot_bytes = native.pool.slot_bytes();

    let mut pos = 0usize;
    while pos < rel_paths.len() && *total_bytes < max_total_bytes {
        let chunk_end = pos.saturating_add(slot_count).min(rel_paths.len());
        let chunk_len = chunk_end.saturating_sub(pos);
        let mut path_bufs = [[0u8; 4096]; SOURCE_SLAB_SLOTS];
        let mut path_lens = [0usize; SOURCE_SLAB_SLOTS];
        let mut valid_idx = [0usize; SOURCE_SLAB_SLOTS];
        let mut valid_count = 0usize;

        for local in 0..chunk_len {
            let abs_idx = pos.wrapping_add(local);
            if let Some(joined) = join_into_buf(native.prefix(), rel_paths[abs_idx], &mut path_bufs[local]) {
                path_lens[local] = joined.len();
                valid_idx[valid_count] = local;
                valid_count = valid_count.wrapping_add(1);
            }
        }
        if valid_count == 0 {
            pos = chunk_end;
            continue;
        }

        let mut reqs = [BatchReadReq { path: &[], slot_index: 0, max_bytes: 0, expected_len: None };
            SOURCE_SLAB_SLOTS];
        let mut outcomes: [Result<BatchReadOutcome, BulkError>; SOURCE_SLAB_SLOTS] =
            [Err(BulkError::InvalidPath { index: 0 }); SOURCE_SLAB_SLOTS];

        let read_cap = slot_bytes.min(max_file_bytes);
        for slot in 0..valid_count {
            let local = valid_idx[slot];
            let path_bytes = &path_bufs[local][..path_lens[local]];
            reqs[slot] = BatchReadReq {
                path: path_bytes,
                slot_index: slot,
                max_bytes: read_cap,
                expected_len: None,
            };
        }

        if native
            .reader
            .read_batch_into_slab(
                &reqs[..valid_count],
                &mut native.pool,
                &mut outcomes[..valid_count],
            )
            .is_err()
        {
            // Never silently drop the chunk if the ring rejected the batch: complete via Dir.
            read_dir_slice_lenient(
                cx,
                &native.root,
                pos,
                &rel_paths[pos..chunk_end],
                max_file_bytes,
                max_total_bytes,
                total_bytes,
                read_buf,
                ignore,
                on_file,
            );
            pos = chunk_end;
            continue;
        }

        for slot in 0..valid_count {
            if *total_bytes >= max_total_bytes {
                break;
            }
            let remaining = max_total_bytes.saturating_sub(*total_bytes);
            let cap = remaining.min(max_file_bytes);
            if cap == 0 {
                break;
            }
            let local = valid_idx[slot];
            let abs_idx = pos.wrapping_add(local);
            match outcomes[slot] {
                Ok(BatchReadOutcome { bytes_read, truncated: false }) => {
                    if bytes_read > cap {
                        continue;
                    }
                    if let Ok(buf) = native.pool.slot_slice(slot)
                        && let Some(slice) = buf.get(..bytes_read)
                        && let Ok(text) = core::str::from_utf8(slice)
                    {
                        *total_bytes = total_bytes.saturating_add(text.len());
                        on_file(abs_idx, text);
                    }
                }
                Ok(BatchReadOutcome { truncated: true, .. }) => {
                    // Oversized mutable workspace file (> 256 KiB): stat & read via `Dir` rather
                    // than `SealedRoMap` so concurrent edits cannot SIGBUS.
                    read_dir_slice_lenient(
                        cx,
                        &native.root,
                        abs_idx,
                        &rel_paths[abs_idx..=abs_idx],
                        cap,
                        max_total_bytes,
                        total_bytes,
                        read_buf,
                        ignore,
                        on_file,
                    );
                }
                Err(_) => {}
            }
        }
        pos = chunk_end;
    }
}

#[cfg(any(
    target_os = "macos",
    all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
))]
fn read_native_batch_strict(
    cx: &Cx,
    native: &mut NativeLoader,
    rel_paths: &[Path],
    max_file_bytes: usize,
    read_buf: &mut Bytes<'_>,
    on_file: &mut impl FnMut(usize, &str) -> Result<(), crate::CliError>,
) -> Result<(), crate::CliError> {
    let slot_count = native.pool.slot_count().min(SOURCE_SLAB_SLOTS);
    let slot_bytes = native.pool.slot_bytes();

    let mut pos = 0usize;
    while pos < rel_paths.len() {
        crate::check_cancelled()?;
        let chunk_end = pos.saturating_add(slot_count).min(rel_paths.len());
        let chunk_len = chunk_end.saturating_sub(pos);
        let mut path_bufs = [[0u8; 4096]; SOURCE_SLAB_SLOTS];
        let mut path_lens = [0usize; SOURCE_SLAB_SLOTS];

        for local in 0..chunk_len {
            let abs_idx = pos.wrapping_add(local);
            let Some(joined) = join_into_buf(native.prefix(), rel_paths[abs_idx].as_str(), &mut path_bufs[local]) else {
                return Err(crate::CliError::Text {
                    what: "`blaze codemod`: source path exceeds OS path limit",
                });
            };
            path_lens[local] = joined.len();
        }

        let mut reqs = [BatchReadReq { path: &[], slot_index: 0, max_bytes: 0, expected_len: None };
            SOURCE_SLAB_SLOTS];
        let mut outcomes: [Result<BatchReadOutcome, BulkError>; SOURCE_SLAB_SLOTS] =
            [Err(BulkError::InvalidPath { index: 0 }); SOURCE_SLAB_SLOTS];

        let read_cap = slot_bytes.min(max_file_bytes);
        for local in 0..chunk_len {
            reqs[local] = BatchReadReq {
                path: &path_bufs[local][..path_lens[local]],
                slot_index: local,
                max_bytes: read_cap,
                expected_len: None,
            };
        }

        native
            .reader
            .read_batch_into_slab(&reqs[..chunk_len], &mut native.pool, &mut outcomes[..chunk_len])
            .map_err(|err| bulk_err_to_cli(err, rel_paths[pos].as_str()))?;

        for local in 0..chunk_len {
            crate::check_cancelled()?;
            let abs_idx = pos.wrapping_add(local);
            match outcomes[local] {
                Ok(BatchReadOutcome { bytes_read, truncated: false }) => {
                    let buf = native
                        .pool
                        .slot_slice(local)
                        .map_err(|err| bulk_err_to_cli(err, rel_paths[abs_idx].as_str()))?;
                    let Some(slice) = buf.get(..bytes_read) else {
                        return Err(crate::CliError::Text {
                            what: "`blaze codemod`: fixed slab read out of bounds",
                        });
                    };
                    let text = core::str::from_utf8(slice).map_err(|_| crate::CliError::Text {
                        what: "`blaze codemod`: `.rs` source file is not valid UTF-8",
                    })?;
                    on_file(abs_idx, text)?;
                }
                Ok(BatchReadOutcome { truncated: true, .. }) => {
                    // Oversized mutable workspace file (> 256 KiB): stat & read via `Dir` with
                    // strict byte cap so concurrent editor truncation cannot SIGBUS.
                    read_strict_via_dir(cx, &native.root, &rel_paths[abs_idx], max_file_bytes, read_buf)?;
                    let text = core::str::from_utf8(read_buf.as_slice()).map_err(|_| {
                        crate::CliError::Text {
                            what: "`blaze codemod`: `.rs` source file is not valid UTF-8",
                        }
                    })?;
                    on_file(abs_idx, text)?;
                }
                Err(err) => return Err(bulk_err_to_cli(err, rel_paths[abs_idx].as_str())),
            }
        }
        pos = chunk_end;
    }
    Ok(())
}

#[cfg(any(
    target_os = "macos",
    all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
))]
fn bulk_err_to_cli(err: BulkError, rel: &str) -> crate::CliError {
    crate::CliError::Fs(bulk_fs_error(err, rel))
}

#[cfg(any(
    target_os = "macos",
    all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
))]
fn bulk_fs_error(err: BulkError, rel: &str) -> FsError {
    let kind = match err {
        BulkError::Os { errno: blaze_sys::Errno::NoEnt, .. } => bstd::fs::FsKind::NotFound,
        BulkError::Os { errno: blaze_sys::Errno::IsDir, .. } => bstd::fs::FsKind::IsADirectory,
        BulkError::Os { errno: blaze_sys::Errno::NotDir, .. } => bstd::fs::FsKind::NotADirectory,
        other => bstd::fs::FsKind::Driver(std::format!("{rel}: {other}")),
    };
    FsError {
        op: bstd::fs::FsOp::Read,
        path: blaze_core::DirName::Root,
        kind,
    }
}

/// Reads an entire host binary file (such as `blaze-launcher`) into an owned buffer through a
/// 2 MiB-aligned [`FixedSlabPool`] via [`read_host_file_chunked`] across Linux, macOS, and
/// Windows (zero `mmap` aliasing UB, zero sequential 64 KiB read loops, zero ambient
/// `std::fs::read`), recording telemetry into [`workspace_bulk_stats`].
pub(crate) fn read_host_file_bytes<'a>(
    path: &str,
    alloc: Alloc<'a>,
) -> Result<AVec<'a, u8>, ReadFileError> {
    let bytes = path.as_bytes();
    if bytes.is_empty() || bytes.contains(&0) {
        return Err(ReadFileError::InvalidPath);
    }
    let mut pool = FixedSlabPool::try_new(FixedSlabPoolOpts {
        slot_bytes: SOURCE_SLAB_SLOT_BYTES,
        slot_count: 1,
        policy: SlabPolicy::TransparentHugePage,
    })
    .map_err(|err| match err {
        BulkError::Os { errno, .. } => ReadFileError::Os(errno),
        _ => ReadFileError::Os(blaze_sys::Errno::NoMem),
    })?;
    let mut stats = BulkStats::default();
    let mut out = OwnVec::new_in(alloc);
    read_host_file_chunked(bytes, &mut pool, &mut stats, &mut |chunk| {
        out.extend_from_slice(chunk);
    })
    .map_err(|err| match err {
        BulkError::InvalidPath { .. } => ReadFileError::InvalidPath,
        BulkError::Os { errno, .. } => ReadFileError::Os(errno),
        _ => ReadFileError::Os(blaze_sys::Errno::Io),
    })?;
    record_bulk_stats(stats);
    Ok(out)
}
