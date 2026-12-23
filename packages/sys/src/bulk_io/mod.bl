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
    /// Minimum required bytes, capped at `max_bytes`. Only a probe determines truncation.
    pub expected_len: Option<usize>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct BatchReadOutcome {
    pub bytes_read: usize,
    pub truncated: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ReadAction {
    /// Read a nonempty window into the slot at the same offset.
    Read { offset: usize, len: usize },
    /// Read one byte from the same open file into a separate scratch buffer.
    ProbeCap { offset: u64 },
    Complete(BatchReadOutcome),
    Error(BulkError),
}

#[derive(Clone, Copy)]
enum ReadState {
    Reading,
    ProbingCap,
    Done(BatchReadOutcome),
    Failed(BulkError),
}

/// Progress of one bounded read. A partial read may be the final bytes of the
/// file, so charge a short-read retry only when more bytes actually arrive.
pub struct ReadProgress {
    state: ReadState,
    max_bytes: usize,
    minimum: usize,
    exhausted_expected: usize,
    max_step: usize,
    after_short_read: bool,
    transferred: usize,
    retries: usize,
}

impl ReadProgress {
    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn new(max_bytes: usize, expected_len: Option<usize>, max_step: usize) -> Self {
        let minimum = expected_len.unwrap_or(0).min(max_bytes);
        Self {
            state: if max_bytes == 0 { ReadState::ProbingCap } else { ReadState::Reading },
            max_bytes,
            minimum,
            exhausted_expected: match expected_len {
                Some(_) => minimum,
                None => max_bytes,
            },
            max_step: if max_step == 0 { 1 } else { max_step },
            after_short_read: false,
            transferred: 0,
            retries: 0,
        }
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    fn step_len(&self) -> usize {
        self.max_bytes.saturating_sub(self.transferred).min(self.max_step)
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn next_action(&self) -> ReadAction {
        match self.state {
            ReadState::Reading => ReadAction::Read {
                offset: self.transferred,
                len: self.step_len(),
            },
            ReadState::ProbingCap => ReadAction::ProbeCap { offset: crate::usize_to_u64(self.transferred) },
            ReadState::Done(outcome) => ReadAction::Complete(outcome),
            ReadState::Failed(err) => ReadAction::Error(err),
        }
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn on_read(&mut self, result: Result<usize, Errno>, stats: &mut BulkStats) {
        match self.state {
            ReadState::Reading => {}
            ReadState::ProbingCap | ReadState::Done(_) | ReadState::Failed(_) => return,
        }
        match result {
            Ok(0) => {
                if self.transferred < self.minimum {
                    self.fail_short(self.minimum);
                } else {
                    self.complete(false, stats);
                }
            }
            Ok(n) => {
                if self.after_short_read && !self.try_retry(stats) {
                    self.fail_short(self.exhausted_expected);
                    return;
                }
                let step_len = self.step_len();
                let advanced = n.min(step_len);
                self.transferred = self.transferred.saturating_add(advanced);
                if self.transferred >= self.max_bytes {
                    self.after_short_read = false;
                    self.state = ReadState::ProbingCap;
                } else {
                    self.after_short_read = advanced < step_len;
                }
            }
            Err(Errno::Intr | Errno::Again) => {
                if !self.try_retry(stats) {
                    self.fail_short(self.exhausted_expected);
                }
            }
            Err(errno) => {
                self.state = ReadState::Failed(BulkError::Os { op: BulkOp::ReadFixed, errno });
            }
        }
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    pub fn on_probe(&mut self, result: Result<usize, Errno>, stats: &mut BulkStats) {
        match self.state {
            ReadState::ProbingCap => {}
            ReadState::Reading | ReadState::Done(_) | ReadState::Failed(_) => return,
        }
        match result {
            Ok(n) => self.complete(n != 0, stats),
            Err(errno) => {
                if matches!(errno, Errno::Intr | Errno::Again) && self.try_retry(stats) {
                    return;
                }
                self.state = ReadState::Failed(BulkError::Os { op: BulkOp::ReadFixed, errno });
            }
        }
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    fn try_retry(&mut self, stats: &mut BulkStats) -> bool {
        if self.retries >= MAX_SHORT_IO_RETRIES {
            return false;
        }
        self.retries = self.retries.saturating_add(1);
        stats.short_io_retries = stats.short_io_retries.saturating_add(1);
        true
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    fn fail_short(&mut self, expected: usize) {
        self.state = ReadState::Failed(BulkError::ShortIoExhausted {
            op: BulkOp::ReadFixed,
            offset: 0,
            transferred: self.transferred,
            expected,
        });
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    fn complete(&mut self, truncated: bool, stats: &mut BulkStats) {
        stats.fixed_reads = stats.fixed_reads.saturating_add(1);
        self.state = ReadState::Done(BatchReadOutcome { bytes_read: self.transferred, truncated });
    }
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
    validate_write_ranges(WriteRanges::Bytes(slices))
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
    validate_write_ranges(WriteRanges::Fixed(slices))
}

// Both passes must see the same ranges. A callback could change its answers
// between the checked first pass and the overlap scan.
#[derive(Clone, Copy)]
enum WriteRanges<'a> {
    Bytes(&'a [DisjointWrite<'a>]),
    Fixed(&'a [FixedSliceWrite]),
}

impl<'a> WriteRanges<'a> {
    #[blaze::noalloc]
    #[blaze::nopanic]
    fn split_first(self) -> Option<(u64, usize, Self)> {
        match self {
            Self::Bytes(slices) => {
                let (slice, tail) = slices.split_first()?;
                Some((slice.file_offset, slice.bytes.len(), Self::Bytes(tail)))
            }
            Self::Fixed(slices) => {
                let (slice, tail) = slices.split_first()?;
                Some((slice.file_offset, slice.len, Self::Fixed(tail)))
            }
        }
    }
}

#[blaze::noalloc]
fn validate_write_ranges(slices: WriteRanges<'_>) -> Result<u64, BulkError> {
    let overflow: BulkError =
        BulkError::InvalidArg { op: BulkOp::WriteFixed, what: "file range overflows" };
    let mut total: u64 = 0;
    let mut prev_start: u64 = 0;
    let mut prev_end: u64 = 0;
    let mut prev_len: usize = 0;
    let mut has_prev: bool = false;
    let mut sorted: bool = true;

    // Single O(N) fast pass: validate every range bound and total byte count, catch immediate
    // adjacent overlaps in O(1), and prove disjointness in O(N) whenever ranges are sorted.
    let mut rest = slices;
    while let Some((offset, len, tail)) = rest.split_first() {
        rest = tail;
        if len == 0 {
            continue;
        }
        let bytes: u64 = crate::usize_to_u64(len);
        let end: u64 = offset.checked_add(bytes).ok_or(overflow)?;
        if end > u64::from_ne_bytes(i64::MAX.to_ne_bytes()) {
            return Err(overflow);
        }
        total = total.checked_add(bytes).ok_or(overflow)?;
        if has_prev && offset < prev_end {
            if prev_start < end {
                return Err(BulkError::OverlappingWrite {
                    first_offset: prev_start,
                    first_len: prev_len,
                    second_offset: offset,
                    second_len: len,
                });
            }
            sorted = false;
        }
        prev_start = offset;
        prev_end = end;
        prev_len = len;
        has_prev = true;
    }

    if sorted {
        return Ok(total);
    }

    // Slow path for genuinely out-of-order ranges (no heap allocation permitted here): all
    // individual bounds were already proven <= i64::MAX in the linear pass above.
    rest = slices;
    while let Some((first_offset, first_len, tail)) = rest.split_first() {
        rest = tail;
        if first_len == 0 {
            continue;
        }
        let first_end: u64 = first_offset.wrapping_add(crate::usize_to_u64(first_len));
        let mut others = tail;
        while let Some((second_offset, second_len, next)) = others.split_first() {
            others = next;
            if second_len == 0 || second_offset >= first_end {
                continue;
            }
            let second_end: u64 = second_offset.wrapping_add(crate::usize_to_u64(second_len));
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
        let Ok(len) = usize::try_from(written) else {
            return Err(BulkError::InvalidArg {
                op: BulkOp::WriteFixed,
                what: "written length exceeds usize",
            });
        };
        Ok(len)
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
    if !matches!(offset.checked_add(crate::usize_to_u64(expected)), Some(end) if end <= u64::from_ne_bytes(i64::MAX.to_ne_bytes())) {
        return Err(BulkError::InvalidArg { op: BulkOp::ReadFixed, what: "output read range overflows" });
    }
    let mut transferred = 0;
    let mut retries = 0;
    while transferred < expected {
        let at = offset + crate::usize_to_u64(transferred);
        let remaining = dst.get_mut(transferred..).ok_or(BulkError::InvalidArg {
            op: BulkOp::ReadFixed,
            what: "output read position exceeds buffer",
        })?;
        match crate::posix::io::pread(fd, remaining, at) {
            Ok(0) => break,
            Ok(count) if count > remaining.len() => {
                return Err(BulkError::Os { op: BulkOp::ReadFixed, errno: Errno::Overflow });
            }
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
    // InvalidPath identifies the failed request in a batch. Only validation
    // errors belong here, so propagate any other errno with its operation.
    match crate::Path::in_buffer(path, buffer) {
        Ok(path) => Ok(path),
        Err(Errno::Inval | Errno::NameTooLong) => Err(BulkError::InvalidPath { index }),
        Err(errno) => Err(BulkError::Os { op: BulkOp::Open, errno }),
    }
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
                    let overflow = BulkError::Os { op: BulkOp::ReadFixed, errno: Errno::Overflow };
                    let chunk = buf.get(..n).ok_or(overflow)?;
                    offset = offset.checked_add(crate::usize_to_u64(n)).ok_or(overflow)?;
                    retries = 0;
                    stats.fixed_reads = stats.fixed_reads.saturating_add(1);
                    on_chunk(chunk);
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

#[cfg(test)]
mod validate_write_ranges_tests {
    use super::{
        BulkError, BulkOp, DisjointWrite, FixedSliceWrite, WriteRanges, validate_disjoint_writes,
        validate_write_ranges,
    };

    #[test]
    fn sorted_disjoint_and_touching_ranges_validate_in_linear_pass() {
        let mut writes = vec![DisjointWrite { file_offset: 0, bytes: b"x" }; 20_000];
        for (i, write) in writes.iter_mut().enumerate() {
            write.file_offset = crate::usize_to_u64(i);
        }
        assert_eq!(validate_disjoint_writes(&writes), Ok(crate::usize_to_u64(writes.len())));

        let slices: [DisjointWrite<'_>; 3] = [
            DisjointWrite { file_offset: 0, bytes: b"abcd" },
            DisjointWrite { file_offset: 4, bytes: b"" },
            DisjointWrite { file_offset: 4, bytes: b"ef" },
        ];
        assert_eq!(validate_disjoint_writes(&slices), Ok(6));
    }

    #[test]
    fn unsorted_disjoint_and_overlapping_and_overflow_ranges_are_verified() {
        let unsorted_ok: [DisjointWrite<'_>; 3] = [
            DisjointWrite { file_offset: 100, bytes: b"aaaa" },
            DisjointWrite { file_offset: 0, bytes: b"bb" },
            DisjointWrite { file_offset: 50, bytes: b"ccc" },
        ];
        assert_eq!(validate_disjoint_writes(&unsorted_ok), Ok(9));
        let fixed = unsorted_ok.map(|write| FixedSliceWrite {
            file_offset: write.file_offset,
            slot_index: 0,
            slot_offset: 0,
            len: write.bytes.len(),
        });
        assert_eq!(validate_write_ranges(WriteRanges::Fixed(&fixed)), Ok(9));

        let sorted_overlap: [DisjointWrite<'_>; 2] = [
            DisjointWrite { file_offset: 10, bytes: b"abcd" },
            DisjointWrite { file_offset: 13, bytes: b"xy" },
        ];
        assert_eq!(
            validate_disjoint_writes(&sorted_overlap),
            Err(BulkError::OverlappingWrite {
                first_offset: 10,
                first_len: 4,
                second_offset: 13,
                second_len: 2,
            })
        );

        let unsorted_overlap: [DisjointWrite<'_>; 3] = [
            DisjointWrite { file_offset: 100, bytes: b"abcd" },
            DisjointWrite { file_offset: 0, bytes: b"xy" },
            DisjointWrite { file_offset: 102, bytes: b"zz" },
        ];
        assert_eq!(
            validate_disjoint_writes(&unsorted_overlap),
            Err(BulkError::OverlappingWrite {
                first_offset: 100,
                first_len: 4,
                second_offset: 102,
                second_len: 2,
            })
        );

        let overflow: [DisjointWrite<'_>; 1] =
            [DisjointWrite { file_offset: u64::from_ne_bytes(i64::MAX.to_ne_bytes()), bytes: b"a" }];
        assert_eq!(
            validate_disjoint_writes(&overflow),
            Err(BulkError::InvalidArg { op: BulkOp::WriteFixed, what: "file range overflows" })
        );
    }
}
