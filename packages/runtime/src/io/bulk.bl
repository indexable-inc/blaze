//! Zero-LCD hardware-floor bulk file/slab I/O (`blaze_sys::bulk_io`) + sans-IO [`SimBulkIo`].
//!
//! - **Linux:** per-core `io_uring` ring + `IORING_REGISTER_BUFFERS` (2 MiB hugepage
//!   [`FixedSlabPool`]) + `IORING_REGISTER_FILES` + linked `OPENAT -> READ_FIXED -> CLOSE`
//!   batch reads + `fallocate` & parallel `IORING_OP_WRITE_FIXED` disjoint writes +
//!   long-lived [`SealedRoMap`] (`PROT_READ` + `MADV_HUGEPAGE` + `MADV_WILLNEED`).
//! - **macOS:** 2 MiB-aligned [`FixedSlabPool`] + positioned `pread`/`pwrite` +
//!   `F_PREALLOCATE` + `F_BARRIERFSYNC`/`F_FULLFSYNC` + [`SealedRoMap`].
//! - **Windows:** 2 MiB-aligned `VirtualAlloc` [`FixedSlabPool`] + `OVERLAPPED` offset
//!   `ReadFile`/`WriteFile` + `CreateFileMapping`/`MapViewOfFile` [`SealedRoMap`].
//! - **Simulation:** deterministic sans-IO [`SimBulkIo`] implementing the exact same
//!   [`BulkReader`], [`SliceWriter`], [`BulkWriter`], and [`BulkIo`] traits.

pub mod sim;
#[cfg(test)]
mod tests;

use blaze_sys::Errno;
pub use blaze_sys::bulk_io::{
    AtomicBulkStats, BatchReadOutcome, BatchReadReq, BulkError, BulkIo, BulkOp, BulkReader,
    BulkStats, BulkWriter, DisjointWrite, FixedSlabPool, FixedSlabPoolOpts, FixedSliceWrite,
    MAX_RING_BATCH, MAX_SHORT_IO_RETRIES, SLAB_ALIGN, SealedRoMap, SlabBacking, SlabPolicy,
    SliceWriter, validate_disjoint_fixed_writes, validate_disjoint_writes,
};
#[cfg(any(
    target_os = "macos",
    all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
))]
use blaze_sys::bulk_io::NativeBulkReader;

/// Legacy host-driver exports retained solely for `blaze-cli` (`build/link.rs` and
/// `source_io.rs`) until it migrates to `NativeDirAnchor` and `AnchoredBulkReader`.
pub use blaze_sys::bulk_io::read_host_file_chunked;
/// Legacy host-driver writer for `blaze-cli`'s `build/link.rs` pending migration to `NativeDirAnchor`.
#[cfg(any(
    target_os = "macos",
    windows,
    all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
))]
pub use blaze_sys::bulk_io::NativeSliceWriter;
/// Legacy host-driver read for `blaze-cli`'s `build/link.rs` pending migration to `AnchoredBulkReader`.
#[cfg(any(target_os = "linux", target_os = "macos"))]
pub use blaze_sys::bulk_io::read_output_slice_at;

pub use self::sim::{
    SimBulkFaults, SimBulkIo, SimBulkPlant, SimBulkReader, SimRoMap, SimSliceWriter,
};

#[cfg(any(target_os = "linux", target_os = "macos"))]
use blaze_own::Share as _;

/// Platform-native [`BulkReader`] pinned to a live [`crate::fs::Dir`] root descriptor so the
/// underlying directory fd can never close while this reader exists.
#[cfg(any(
    target_os = "macos",
    all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
))]
pub struct AnchoredBulkReader {
    // Field order: drop the reader/ring before releasing the Arc holding the root directory fd.
    reader: NativeBulkReader<'static>,
    _pin: blaze_own::Arc<crate::rt::NativeRootDir, blaze_own::SharedAlloc<'static>>,
}

#[cfg(any(
    target_os = "macos",
    all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
))]
impl BulkReader for AnchoredBulkReader {
    fn read_batch_into_slab(
        &mut self,
        requests: &[BatchReadReq<'_>],
        pool: &mut FixedSlabPool,
        outcomes: &mut [Result<BatchReadOutcome, BulkError>],
    ) -> Result<usize, BulkError> {
        self.reader.read_batch_into_slab(requests, pool, outcomes)
    }

    fn read_file_into_slot(
        &mut self,
        path: &[u8],
        slot_index: usize,
        max_bytes: usize,
        pool: &mut FixedSlabPool,
    ) -> Result<BatchReadOutcome, BulkError> {
        self.reader.read_file_into_slot(path, slot_index, max_bytes, pool)
    }

    fn stats(&self) -> BulkStats {
        self.reader.stats()
    }
}

/// Pinned native OS directory anchor derived from a live [`crate::fs::Dir`], keeping the
/// underlying root directory descriptor alive while bulk operations execute against it.
pub struct NativeDirAnchor<'a> {
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    pin: blaze_own::Arc<crate::rt::NativeRootDir, blaze_own::SharedAlloc<'static>>,
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    fd: blaze_sys::Fd,
    prefix: Option<&'a str>,
}

impl<'a> NativeDirAnchor<'a> {
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    pub(crate) fn new(
        pin: blaze_own::Arc<crate::rt::NativeRootDir, blaze_own::SharedAlloc<'static>>,
        fd: blaze_sys::Fd,
        prefix: Option<&'a str>,
    ) -> Self {
        Self { pin, fd, prefix }
    }

    /// Relative subdirectory prefix beneath the pinned root directory, if any.
    #[inline]
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn prefix(&self) -> Option<&'a str> {
        self.prefix
    }

    /// Opens a platform-native [`AnchoredBulkReader`] pinned to this directory descriptor.
    #[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
    pub fn open_reader(&self) -> Result<AnchoredBulkReader, BulkError> {
        let reader = NativeBulkReader::new_at(self.fd)?;
        Ok(AnchoredBulkReader { reader, _pin: self.pin.share() })
    }

    /// Opens a platform-native [`AnchoredBulkReader`] pinned to this directory descriptor.
    #[cfg(target_os = "macos")]
    pub fn open_reader(&self) -> Result<AnchoredBulkReader, BulkError> {
        Ok(AnchoredBulkReader {
            reader: NativeBulkReader::new_at(self.fd),
            _pin: self.pin.share(),
        })
    }

    /// Opens a long-lived read-only [`SealedRoMap`] over a sealed immutable file beneath this
    /// pinned directory descriptor.
    ///
    /// # Safety
    /// The caller must guarantee the target file is immutable/sealed (never modified or truncated
    /// for the lifetime of the returned [`SealedRoMap`]).
    #[cfg(any(target_os = "linux", target_os = "macos"))]
    #[expect(
        unsafe_code,
        reason = "forwards SealedRoMap::open_at immutability contract to callers owning sealed files"
    )]
    pub unsafe fn open_ro_map(
        &self,
        rel_path: &[u8],
        stats: &mut BulkStats,
    ) -> Result<SealedRoMap, BulkError> {
        let mut buf = [0u8; 4096];
        let sys_path = blaze_sys::Path::in_buffer(rel_path, &mut buf)
            .map_err(|_| BulkError::InvalidPath { index: 0 })?;
        // SAFETY: caller upholds `open_ro_map`'s immutable backing-file contract.
        unsafe { SealedRoMap::open_at(self.fd, sys_path, stats) }
    }
}
