//! Platform-native bulk file I/O over reusable aligned slabs.

use core::fmt;
use core::sync::atomic::{AtomicU64, Ordering};

use crate::Errno;

pub mod ro_map;
pub mod slab;
#[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
pub mod linux;
#[cfg(target_os = "macos")]
pub mod macos;
#[cfg(windows)]
pub mod windows;

pub use ro_map::SealedRoMap;
pub use slab::FixedSlabPool;
#[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
pub use linux::{
    LinuxBulkIo as NativeBulkIo, LinuxBulkReader as NativeBulkReader,
    LinuxSliceWriter as NativeSliceWriter,
};
#[cfg(target_os = "macos")]
pub use macos::{
    MacosBulkIo as NativeBulkIo, MacosBulkReader as NativeBulkReader,
    MacosSliceWriter as NativeSliceWriter,
};
#[cfg(windows)]
pub use windows::{
    WindowsBulkIo as NativeBulkIo, WindowsBulkReader as NativeBulkReader,
    WindowsSliceWriter as NativeSliceWriter,
};

pub const SLAB_ALIGN: usize = 2 * 1024 * 1024;
pub const MAX_SHORT_IO_RETRIES: usize = 64;
pub const MAX_RING_BATCH: usize = 128;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SlabPolicy {
    HugePagePreferred,
    TransparentHugePage,
    StrictHugetlb,
    StandardAligned,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SlabBacking {
    Hugetlb2M,
    TransparentHugePage2M,
    AlignedAnon2M,
    VirtualAlloc2M,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FixedSlabPoolOpts {
    pub slot_bytes: usize,
    pub slot_count: usize,
    pub policy: SlabPolicy,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BulkOp {
    SlabAlloc,
    RingSetup,
    RingRegister,
    Open,
    Stat,
    Preallocate,
    ReadFixed,
    WriteFixed,
    RoMap,
    SyncData,
    SyncFull,
    Close,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BulkError {
    Os { op: BulkOp, errno: Errno },
    InvalidArg { op: BulkOp, what: &'static str },
    InvalidPath { index: usize },
    SlotOutOfRange { slot: usize, slot_count: usize },
    BufferTooSmall { needed: usize, capacity: usize },
    OverlappingWrite {
        first_offset: u64,
        first_len: usize,
        second_offset: u64,
        second_len: usize,
    },
    ShortIoExhausted { op: BulkOp, offset: u64, transferred: usize, expected: usize },
    OutputMismatch { requests: usize, outcomes: usize },
    UnsupportedTarget { op: BulkOp },
}

impl fmt::Display for BulkError {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::Os { op, errno } => write!(out, "{op:?} failed ({errno:?})"),
            Self::InvalidArg { op, what } => write!(out, "invalid argument for {op:?} ({what})"),
            Self::InvalidPath { index } => write!(out, "invalid path at index {index}"),
            Self::SlotOutOfRange { slot, slot_count } => {
                write!(out, "slot {slot} is outside the pool of {slot_count} slots")
            }
            Self::BufferTooSmall { needed, capacity } => {
                write!(out, "need {needed} bytes but the buffer holds {capacity}")
            }
            Self::OverlappingWrite { first_offset, first_len, second_offset, second_len } => {
                write!(out, "write of {first_len} bytes at {first_offset} overlaps write of {second_len} bytes at {second_offset}")
            }
            Self::ShortIoExhausted { op, offset, transferred, expected } => {
                write!(out, "{op:?} at {offset} transferred {transferred} of {expected} bytes")
            }
            Self::OutputMismatch { requests, outcomes } => {
                write!(out, "{requests} requests require {requests} outcomes, got {outcomes}")
            }
            Self::UnsupportedTarget { op } => write!(out, "{op:?} is unsupported on this target"),
        }
    }
}

impl core::error::Error for BulkError {}

#[derive(Default, Copy, Clone, PartialEq, Eq, Debug)]
pub struct BulkStats {
    pub fixed_reads: u64,
    pub fixed_writes: u64,
    pub mmap_ro_maps: u64,
    pub short_io_retries: u64,
}

impl BulkStats {
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub const fn saturating_add(self, other: Self) -> Self {
        Self {
            fixed_reads: self.fixed_reads.saturating_add(other.fixed_reads),
            fixed_writes: self.fixed_writes.saturating_add(other.fixed_writes),
            mmap_ro_maps: self.mmap_ro_maps.saturating_add(other.mmap_ro_maps),
            short_io_retries: self.short_io_retries.saturating_add(other.short_io_retries),
        }
    }
}

#[derive(Default)]
pub struct AtomicBulkStats {
    fixed_reads: AtomicU64,
    fixed_writes: AtomicU64,
    mmap_ro_maps: AtomicU64,
    short_io_retries: AtomicU64,
}

impl AtomicBulkStats {
    pub const fn new() -> Self {
        Self {
            fixed_reads: AtomicU64::new(0),
            fixed_writes: AtomicU64::new(0),
            mmap_ro_maps: AtomicU64::new(0),
            short_io_retries: AtomicU64::new(0),
        }
    }

    pub fn record_fixed_read(&self, count: u64) {
        Self::record(&self.fixed_reads, count);
    }

    pub fn record_fixed_write(&self, count: u64) {
        Self::record(&self.fixed_writes, count);
    }

    pub fn record_mmap_ro_map(&self, count: u64) {
        Self::record(&self.mmap_ro_maps, count);
    }

    pub fn record_short_io_retry(&self, count: u64) {
        Self::record(&self.short_io_retries, count);
    }

    pub fn merge(&self, stats: BulkStats) {
        self.record_fixed_read(stats.fixed_reads);
        self.record_fixed_write(stats.fixed_writes);
        self.record_mmap_ro_map(stats.mmap_ro_maps);
        self.record_short_io_retry(stats.short_io_retries);
    }

    /// Loads each counter independently.
    pub fn snapshot(&self) -> BulkStats {
        BulkStats {
            fixed_reads: self.fixed_reads.load(Ordering::Relaxed),
            fixed_writes: self.fixed_writes.load(Ordering::Relaxed),
            mmap_ro_maps: self.mmap_ro_maps.load(Ordering::Relaxed),
            short_io_retries: self.short_io_retries.load(Ordering::Relaxed),
        }
    }

    fn record(counter: &AtomicU64, count: u64) {
        let _updated = counter.fetch_update(Ordering::Relaxed, Ordering::Relaxed, |value| {
            Some(value.saturating_add(count))
        });
    }
}

#[derive(Clone, Copy, Debug)]
pub struct BatchReadReq<'a> {
    pub path: &'a [u8],
    pub slot_index: usize,
    pub max_bytes: usize,
    pub expected_len: Option<usize>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct BatchReadOutcome {
    pub bytes_read: usize,
    pub truncated: bool,
}

#[derive(Clone, Copy, Debug)]
pub struct DisjointWrite<'a> {
    pub file_offset: u64,
    pub bytes: &'a [u8],
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FixedSliceWrite {
    pub file_offset: u64,
    pub slot_index: usize,
    pub slot_offset: usize,
    pub len: usize,
}

#[blaze::noalloc]
pub fn validate_disjoint_writes(slices: &[DisjointWrite<'_>]) -> Result<u64, BulkError> {
    validate_write_ranges(slices.iter().map(|slice| (slice.file_offset, slice.bytes.len())))
}

#[blaze::noalloc]
pub fn validate_disjoint_fixed_writes(
    pool: &FixedSlabPool,
    slices: &[FixedSliceWrite],
) -> Result<u64, BulkError> {
    for slice in slices {
        if slice.slot_index >= pool.slot_count() {
            return Err(BulkError::SlotOutOfRange {
                slot: slice.slot_index,
                slot_count: pool.slot_count(),
            });
        }
        let end = slice.slot_offset.checked_add(slice.len).ok_or(BulkError::InvalidArg {
            op: BulkOp::WriteFixed,
            what: "slot range overflows",
        })?;
        if end > pool.slot_bytes() {
            return Err(BulkError::BufferTooSmall { needed: end, capacity: pool.slot_bytes() });
        }
    }
    validate_write_ranges(slices.iter().map(|slice| (slice.file_offset, slice.len)))
}

fn validate_write_ranges(
    mut ranges: impl Iterator<Item = (u64, usize)> + Clone,
) -> Result<u64, BulkError> {
    let overflow = BulkError::InvalidArg { op: BulkOp::WriteFixed, what: "file range overflows" };
    let mut total = 0u64;
    while let Some((first_offset, first_len)) = ranges.next() {
        if first_len == 0 {
            continue;
        }
        let first_bytes = u64::try_from(first_len).map_err(|_| overflow)?;
        let first_end = first_offset.checked_add(first_bytes).ok_or(overflow)?;
        if first_end > i64::MAX as u64 {
            return Err(overflow);
        }
        total = total.checked_add(first_bytes).ok_or(overflow)?;
        for (second_offset, second_len) in ranges.clone() {
            if second_len == 0 || second_offset >= first_end {
                continue;
            }
            let second_bytes = u64::try_from(second_len).map_err(|_| overflow)?;
            let second_end = second_offset.checked_add(second_bytes).ok_or(overflow)?;
            if second_end > i64::MAX as u64 {
                return Err(overflow);
            }
            if first_offset < second_end {
                return Err(BulkError::OverlappingWrite {
                    first_offset,
                    first_len,
                    second_offset,
                    second_len,
                });
            }
        }
    }
    Ok(total)
}

pub trait BulkReader {
    fn read_batch_into_slab(
        &mut self,
        requests: &[BatchReadReq<'_>],
        pool: &mut FixedSlabPool,
        outcomes: &mut [Result<BatchReadOutcome, BulkError>],
    ) -> Result<usize, BulkError>;

    fn read_file_into_slot(
        &mut self,
        path: &[u8],
        slot_index: usize,
        max_bytes: usize,
        pool: &mut FixedSlabPool,
    ) -> Result<BatchReadOutcome, BulkError>;

    fn stats(&self) -> BulkStats;
}

pub trait SliceWriter {
    fn prepare_output(&mut self, total_bytes: u64) -> Result<(), BulkError>;

    fn write_disjoint_slices(
        &mut self,
        pool: &mut FixedSlabPool,
        slices: &[DisjointWrite<'_>],
    ) -> Result<u64, BulkError>;

    fn write_fixed_slices(
        &mut self,
        pool: &FixedSlabPool,
        slices: &[FixedSliceWrite],
    ) -> Result<u64, BulkError>;

    fn sync_data(&mut self) -> Result<(), BulkError>;
    fn sync_full(&mut self) -> Result<(), BulkError>;
    fn stats(&self) -> BulkStats;
}

pub trait BulkWriter: SliceWriter {
    fn write_slice_at(
        &mut self,
        pool: &mut FixedSlabPool,
        file_offset: u64,
        bytes: &[u8],
    ) -> Result<usize, BulkError> {
        let written = self.write_disjoint_slices(pool, &[DisjointWrite { file_offset, bytes }])?;
        usize::try_from(written).map_err(|_| BulkError::InvalidArg {
            op: BulkOp::WriteFixed,
            what: "written length exceeds usize",
        })
    }
}

pub trait BulkIo {
    type Reader<'a>: BulkReader where Self: 'a;
    type Writer<'a>: BulkWriter where Self: 'a;
    type RoMap: AsRef<[u8]>;

    fn reader(&mut self) -> Self::Reader<'_>;
    fn open_writer(&mut self, path: &[u8], total_bytes: u64) -> Result<Self::Writer<'_>, BulkError>;

    /// Opens a long-lived read-only mapping over a sealed/immutable file.
    ///
    /// # Safety
    /// The caller must guarantee the backing file is immutable/sealed and will not be modified or
    /// truncated while the returned mapping exists.
    unsafe fn open_ro_map(&mut self, path: &[u8]) -> Result<Self::RoMap, BulkError>;

    fn stats(&self) -> BulkStats;
}

/// Reads back an exact range from an open output image without changing its file position.
#[cfg(any(target_os = "linux", target_os = "macos"))]
pub fn read_output_slice_at(fd: crate::Fd, offset: u64, dst: &mut [u8]) -> Result<(), BulkError> {
    let expected = dst.len();
    if offset.checked_add(expected as u64).is_none_or(|end| end > i64::MAX as u64) {
        return Err(BulkError::InvalidArg { op: BulkOp::ReadFixed, what: "output read range overflows" });
    }
    let mut transferred = 0;
    let mut retries = 0;
    while transferred < expected {
        let at = offset + transferred as u64;
        match crate::posix::io::pread(fd, &mut dst[transferred..], at) {
            Ok(0) => break,
            Ok(count) => {
                transferred += count;
                if transferred == expected {
                    return Ok(());
                }
            }
            Err(Errno::Intr | Errno::Again) => {}
            Err(errno) => return Err(BulkError::Os { op: BulkOp::ReadFixed, errno }),
        }
        if retries == MAX_SHORT_IO_RETRIES {
            break;
        }
        retries += 1;
    }
    if expected == transferred {
        return Ok(());
    }
    Err(BulkError::ShortIoExhausted { op: BulkOp::ReadFixed, offset, transferred, expected })
}

/// Writes an exact range to an open output image without changing its file position.
///
/// Lock-free and zero-copy: multiple worker threads may call this concurrently on disjoint ranges
/// of the same pre-sized descriptor without ring registration, buffer pinning, or mutex contention.
#[cfg(any(target_os = "linux", target_os = "macos"))]
#[blaze::noalloc]
pub fn write_output_slice_at(fd: crate::Fd, offset: u64, bytes: &[u8]) -> Result<(), BulkError> {
    const MAX_PWRITE_CHUNK: usize = 1 << 30;
    let expected = bytes.len();
    if expected == 0 {
        return Ok(());
    }
    if offset.checked_add(expected as u64).is_none_or(|end| end > i64::MAX as u64) {
        return Err(BulkError::InvalidArg {
            op: BulkOp::WriteFixed,
            what: "output write range overflows",
        });
    }
    let mut transferred = 0;
    let mut retries = 0;
    while transferred < expected {
        let at = offset + transferred as u64;
        let chunk_len = (expected - transferred).min(MAX_PWRITE_CHUNK);
        match crate::posix::io::pwrite(fd, &bytes[transferred..transferred + chunk_len], at) {
            Ok(0) => break,
            Ok(count) => {
                transferred += count;
                if transferred == expected {
                    return Ok(());
                }
                if count == chunk_len {
                    continue;
                }
            }
            Err(Errno::Intr | Errno::Again) => {}
            Err(errno) => return Err(BulkError::Os { op: BulkOp::WriteFixed, errno }),
        }
        if retries == MAX_SHORT_IO_RETRIES {
            break;
        }
        retries += 1;
    }
    if expected == transferred {
        return Ok(());
    }
    Err(BulkError::ShortIoExhausted { op: BulkOp::WriteFixed, offset, transferred, expected })
}

/// Safely reads an arbitrary host file from offset 0 to EOF into slot 0 of `pool`, invoking
/// `on_chunk` for each non-empty chunk without `mmap` aliasing hazards (works on Linux, macOS,
/// and Windows; retries `EINTR`/`EAGAIN` up to `MAX_SHORT_IO_RETRIES`).
/// The callback may allocate, for example to append the chunks to an owned buffer.
pub fn read_host_file_chunked(
    path: &[u8],
    pool: &mut FixedSlabPool,
    stats: &mut BulkStats,
    on_chunk: &mut impl FnMut(&[u8]),
) -> Result<u64, BulkError> {
    #[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
    {
        linux::read_host_file_chunked(path, pool, stats, on_chunk)
    }
    #[cfg(target_os = "macos")]
    {
        macos::read_host_file_chunked(path, pool, stats, on_chunk)
    }
    #[cfg(windows)]
    {
        windows::read_host_file_chunked(path, pool, stats, on_chunk)
    }
    #[cfg(not(any(
        target_os = "macos",
        windows,
        all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
    )))]
    {
        let _ = (path, pool, stats, on_chunk);
        Err(BulkError::UnsupportedTarget { op: BulkOp::ReadFixed })
    }
}

#[cfg(any(
    target_os = "macos",
    all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
))]
const UNIX_PATH_BYTES: usize = 4096;

#[cfg(any(
    target_os = "macos",
    all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
))]
#[blaze::noalloc]
#[blaze::nopanic]
fn unix_path<'a>(
    path: &[u8],
    buffer: &'a mut [u8],
    index: usize,
) -> Result<crate::Path<'a>, BulkError> {
    if path.is_empty() {
        return Err(BulkError::InvalidPath { index });
    }
    crate::Path::in_buffer(path, buffer).map_err(|_| BulkError::InvalidPath { index })
}

#[cfg(any(
    target_os = "macos",
    windows,
    all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))
))]
mod host {
    use super::{BulkError, BulkOp, BulkStats, Errno, FixedSlabPool, MAX_SHORT_IO_RETRIES};

    pub(super) enum Stats<'a> {
        Owned(BulkStats),
        Borrowed(&'a mut BulkStats),
    }

    impl Stats<'_> {
        #[blaze::noalloc]
        #[blaze::nopanic]
        pub(super) fn get(&self) -> BulkStats {
            match self {
                Self::Owned(stats) => *stats,
                Self::Borrowed(stats) => **stats,
            }
        }

        #[blaze::noalloc]
        #[blaze::nopanic]
        pub(super) fn get_mut(&mut self) -> &mut BulkStats {
            match self {
                Self::Owned(stats) => stats,
                Self::Borrowed(stats) => stats,
            }
        }
    }

    pub(super) fn read_chunks(
        pool: &mut FixedSlabPool,
        stats: &mut BulkStats,
        on_chunk: &mut impl FnMut(&[u8]),
        max_bytes: usize,
        mut read_at: impl FnMut(&mut [u8], u64) -> Result<usize, Errno>,
    ) -> Result<u64, BulkError> {
        let slot = pool.slot_slice_mut(0)?;
        let mut offset = 0u64;
        let mut retries = 0usize;
        loop {
            let window = slot.len().min(max_bytes);
            let Some(buf) = slot.get_mut(..window) else {
                break;
            };
            match read_at(buf, offset) {
                Ok(0) => break,
                Ok(n) => {
                    retries = 0;
                    stats.fixed_reads = stats.fixed_reads.saturating_add(1);
                    if let Some(chunk) = buf.get(..n) {
                        on_chunk(chunk);
                    }
                    offset = offset.saturating_add(n as u64);
                }
                Err(errno) if matches!(errno, Errno::Intr | Errno::Again) => {
                    if retries >= MAX_SHORT_IO_RETRIES {
                        return Err(BulkError::Os { op: BulkOp::ReadFixed, errno });
                    }
                    retries = retries.saturating_add(1);
                    stats.short_io_retries = stats.short_io_retries.saturating_add(1);
                }
                Err(errno) => return Err(BulkError::Os { op: BulkOp::ReadFixed, errno }),
            }
        }
        Ok(offset)
    }
}

#[cfg(all(test, any(target_os = "linux", target_os = "macos")))]
mod slice_io_tests {
    use super::{BulkError, BulkOp, read_output_slice_at, write_output_slice_at};
    use crate::posix::io::{CWD, OpenFlags, close, openat};
    use crate::posix::proc::{Unlink, unlink_at};

    /// Regression test (Wave 28C): 64 concurrent threads writing disjoint slices via lock-free
    /// `write_output_slice_at` to a single pre-sized descriptor must complete cleanly with zero
    /// hangs and bit-exact readback across all 4,096 slices (16 MiB).
    #[test]
    fn write_output_slice_at_64_threads_disjoint_and_bounded() {
        const WORKERS: usize = 64;
        const SLICES_PER_WORKER: usize = 64;
        const SLICE_LEN: usize = 4096;
        const TOTAL_BYTES: usize = WORKERS * SLICES_PER_WORKER * SLICE_LEN;

        let pid = crate::posix::thread::getpid();
        let path_buf_os = std::env::temp_dir().join(std::format!("blaze-sys-slice-64w-{pid}.bin"));
        let path_str = path_buf_os.to_str().expect("utf8 temp path");
        let mut path_buf = [0u8; 4096];
        let sys_path = crate::Path::in_buffer(path_str.as_bytes(), &mut path_buf).expect("path");
        let _ = unlink_at(CWD, sys_path, Unlink::File);
        let fd = openat(
            CWD,
            sys_path,
            OpenFlags::READ_WRITE
                .with(OpenFlags::CREATE)
                .with(OpenFlags::TRUNCATE)
                .with(OpenFlags::CLOSE_ON_EXEC),
            0o600,
        )
        .expect("create temp output");

        #[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64")))]
        super::NativeSliceWriter::prepare_file(fd.fd(), TOTAL_BYTES as u64).expect("prepare_file");
        #[cfg(not(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "x86_64"))))]
        crate::posix::io::ftruncate(fd.fd(), TOTAL_BYTES as u64).expect("ftruncate");

        // Overflowing range must fail upfront without touching the file.
        assert_eq!(
            write_output_slice_at(fd.fd(), i64::MAX as u64, &[1u8]),
            Err(BulkError::InvalidArg {
                op: BulkOp::WriteFixed,
                what: "output write range overflows",
            }),
        );
        // Empty slice is a no-op.
        write_output_slice_at(fd.fd(), 0, &[]).expect("empty slice");

        let raw_fd = fd.fd();
        std::thread::scope(|scope| {
            for worker in 0..WORKERS {
                scope.spawn(move || {
                    let mut buf = [0u8; SLICE_LEN];
                    for local in 0..SLICES_PER_WORKER {
                        // Interleave stripes across all 64 workers to maximize concurrent inode stress.
                        let slice_id = local * WORKERS + worker;
                        let offset = (slice_id * SLICE_LEN) as u64;
                        let seed = ((slice_id as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 0xa5a5_5a5a) as u32;
                        for (i, byte) in buf.iter_mut().enumerate() {
                            *byte = seed.wrapping_add(i as u32) as u8;
                        }
                        write_output_slice_at(raw_fd, offset, &buf).expect("disjoint slice write");
                    }
                });
            }
        });

        let mut verify = [0u8; SLICE_LEN];
        for slice_id in 0..(WORKERS * SLICES_PER_WORKER) {
            let offset = (slice_id * SLICE_LEN) as u64;
            read_output_slice_at(raw_fd, offset, &mut verify).expect("disjoint slice readback");
            let seed = ((slice_id as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 0xa5a5_5a5a) as u32;
            for (i, &byte) in verify.iter().enumerate() {
                let expected = seed.wrapping_add(i as u32) as u8;
                assert_eq!(byte, expected, "mismatch in slice {slice_id} at byte {i}");
            }
        }

        let _ = close(fd);
        let _ = unlink_at(CWD, sys_path, Unlink::File);
    }
}
