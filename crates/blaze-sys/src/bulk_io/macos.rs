//! Darwin positional I/O and file allocation.

use crate::posix::io::{
    AllocateFlags, CWD, Fstore, OpenFlags, OwnedFd, PosMode, barrier_fsync, ftruncate, full_fsync,
    openat, pread, preallocate, pwrite,
};
use crate::posix::proc::stat_fd;
use crate::{Errno, Fd};

use super::{
    BatchReadOutcome, BatchReadReq, BulkError, BulkIo, BulkOp, BulkReader, BulkStats, BulkWriter,
    DisjointWrite, FixedSlabPool, FixedSliceWrite, MAX_SHORT_IO_RETRIES, SealedRoMap, SliceWriter,
    UNIX_PATH_BYTES, unix_path, validate_disjoint_fixed_writes, validate_disjoint_writes,
};

enum Stats<'a> {
    Owned(BulkStats),
    Borrowed(&'a mut BulkStats),
}

impl Stats<'_> {
    #[blaze::noalloc]
    #[blaze::nopanic]
    fn get(&self) -> BulkStats {
        match self {
            Self::Owned(stats) => *stats,
            Self::Borrowed(stats) => **stats,
        }
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    fn get_mut(&mut self) -> &mut BulkStats {
        match self {
            Self::Owned(stats) => stats,
            Self::Borrowed(stats) => stats,
        }
    }
}

struct IoProgress {
    op: BulkOp,
    offset: u64,
    expected: usize,
    transferred: usize,
    retries: usize,
}

impl IoProgress {
    #[blaze::noalloc]
    #[blaze::nopanic]
    fn new(op: BulkOp, offset: u64, expected: usize) -> Self {
        Self {
            op,
            offset,
            expected,
            transferred: 0,
            retries: 0,
        }
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    fn exhausted(&self) -> BulkError {
        BulkError::ShortIoExhausted {
            op: self.op,
            offset: self.offset,
            transferred: self.transferred,
            expected: self.expected,
        }
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    fn retry(&mut self, stats: &mut BulkStats) -> Result<(), BulkError> {
        if self.retries >= MAX_SHORT_IO_RETRIES {
            return Err(self.exhausted());
        }
        self.retries = self.retries.saturating_add(1);
        stats.short_io_retries = stats.short_io_retries.saturating_add(1);
        Ok(())
    }
}

/// A batch reader resolving paths relative to a borrowed directory descriptor.
pub struct MacosBulkReader<'a> {
    dir: Fd,
    stats: Stats<'a>,
}

impl MacosBulkReader<'static> {
    /// Resolve relative paths from the current working directory.
    #[blaze::noalloc]
    pub fn new() -> Self {
        Self::new_at(CWD)
    }

    /// Resolve relative paths from `dir`, which the caller keeps open during reads.
    #[blaze::noalloc]
    pub fn new_at(dir: Fd) -> Self {
        Self {
            dir,
            stats: Stats::Owned(BulkStats::default()),
        }
    }
}

impl Default for MacosBulkReader<'static> {
    #[blaze::noalloc]
    fn default() -> Self {
        Self::new()
    }
}

impl MacosBulkReader<'_> {
    #[blaze::noalloc]
    fn read_request(
        &mut self,
        request: &BatchReadReq<'_>,
        index: usize,
        pool: &mut FixedSlabPool,
    ) -> Result<BatchReadOutcome, BulkError> {
        let slot = pool.slot_slice_mut(request.slot_index)?;
        let Some(buffer) = slot.get_mut(..request.max_bytes) else {
            return Err(BulkError::BufferTooSmall {
                needed: request.max_bytes,
                capacity: slot.len(),
            });
        };
        let mut path_buffer = [0; UNIX_PATH_BYTES];
        let path = unix_path(request.path, &mut path_buffer, index)?;
        let file = openat(self.dir, path, OpenFlags::READ | OpenFlags::CLOSE_ON_EXEC, 0)
            .map_err(|errno| BulkError::Os { op: BulkOp::Open, errno })?;
        let fd = file.fd();
        let minimum = request.expected_len.unwrap_or(0).min(buffer.len());
        let mut progress = IoProgress::new(
            BulkOp::ReadFixed,
            0,
            request.expected_len.map_or(buffer.len(), |_| minimum),
        );
        let stats = self.stats.get_mut();
        while let Some(remaining) = buffer.get_mut(progress.transferred..) {
            if remaining.is_empty() {
                break;
            }
            let window = remaining.len().min(i32::MAX as usize);
            let Some(chunk) = remaining.get_mut(..window) else {
                break;
            };
            match pread(fd, chunk, progress.transferred as u64) {
                Ok(0) => {
                    if progress.transferred < minimum {
                        return Err(progress.exhausted());
                    }
                    break;
                }
                Ok(count) => {
                    progress.transferred = progress.transferred.saturating_add(count);
                    if count == window && window < remaining.len() {
                        continue;
                    }
                    if request.expected_len.is_none() && count < window {
                        break;
                    }
                    if progress.transferred >= minimum && request.expected_len.is_some() {
                        break;
                    }
                    if count == remaining.len() {
                        break;
                    }
                }
                Err(Errno::Intr | Errno::Again) => {}
                Err(errno) => return Err(BulkError::Os { op: BulkOp::ReadFixed, errno }),
            }
            progress.retry(stats)?;
        }

        let bytes_read = progress.transferred;
        let truncated = if bytes_read < request.max_bytes {
            false
        } else if let Some(expected) = request.expected_len {
            expected > bytes_read
        } else {
            let status = stat_fd(fd).map_err(|errno| BulkError::Os { op: BulkOp::Stat, errno })?;
            status.st_size > bytes_read as i64
        };
        stats.fixed_reads = stats.fixed_reads.saturating_add(1);
        Ok(BatchReadOutcome { bytes_read, truncated })
    }
}

impl BulkReader for MacosBulkReader<'_> {
    #[blaze::noalloc]
    fn read_batch_into_slab(
        &mut self,
        requests: &[BatchReadReq<'_>],
        pool: &mut FixedSlabPool,
        outcomes: &mut [Result<BatchReadOutcome, BulkError>],
    ) -> Result<usize, BulkError> {
        if requests.len() != outcomes.len() {
            return Err(BulkError::OutputMismatch {
                requests: requests.len(),
                outcomes: outcomes.len(),
            });
        }
        let mut successes = 0usize;
        for (index, (request, outcome)) in requests.iter().zip(outcomes).enumerate() {
            *outcome = self.read_request(request, index, pool);
            successes = successes.saturating_add(usize::from(outcome.is_ok()));
        }
        Ok(successes)
    }

    #[blaze::noalloc]
    fn read_file_into_slot(
        &mut self,
        path: &[u8],
        slot_index: usize,
        max_bytes: usize,
        pool: &mut FixedSlabPool,
    ) -> Result<BatchReadOutcome, BulkError> {
        self.read_request(
            &BatchReadReq { path, slot_index, max_bytes, expected_len: None },
            0,
            pool,
        )
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    fn stats(&self) -> BulkStats {
        self.stats.get()
    }
}

/// An owned output descriptor supporting disjoint positional writes.
pub struct MacosSliceWriter<'a> {
    file: OwnedFd,
    stats: Stats<'a>,
}

impl MacosSliceWriter<'static> {
    /// Open an existing output file with its contents intact.
    #[blaze::noalloc]
    pub fn open_at(dir: Fd, path: &[u8]) -> Result<Self, BulkError> {
        Ok(Self::from_owned_fd(open_output(dir, path, OpenFlags::NONE)?))
    }

    /// Create or truncate an output file. Creation permissions are filtered by the process umask.
    #[blaze::noalloc]
    pub fn create_at(dir: Fd, path: &[u8]) -> Result<Self, BulkError> {
        Ok(Self::from_owned_fd(open_output(
            dir,
            path,
            OpenFlags::CREATE | OpenFlags::TRUNCATE,
        )?))
    }

    /// Take ownership of an open output descriptor.
    #[blaze::noalloc]
    pub fn from_owned_fd(file: OwnedFd) -> Self {
        Self { file, stats: Stats::Owned(BulkStats::default()) }
    }
}

#[blaze::noalloc]
fn open_output(dir: Fd, path: &[u8], flags: OpenFlags) -> Result<OwnedFd, BulkError> {
    let mut buffer = [0; UNIX_PATH_BYTES];
    let path = unix_path(path, &mut buffer, 0)?;
    openat(dir, path, OpenFlags::WRITE | OpenFlags::CLOSE_ON_EXEC | flags, 0o666)
        .map_err(|errno| BulkError::Os { op: BulkOp::Open, errno })
}

#[blaze::noalloc]
#[blaze::nopanic]
fn check_write_range(offset: u64, len: usize) -> Result<(), BulkError> {
    // Disjointness validation has already checked unsigned overflow.
    if len != 0 && offset.saturating_add(len as u64) > i64::MAX as u64 {
        return Err(BulkError::InvalidArg {
            op: BulkOp::WriteFixed,
            what: "write range exceeds Darwin's signed file offset",
        });
    }
    Ok(())
}

impl MacosSliceWriter<'_> {
    /// Writes a single positioned slice through a shared staging file. Disjoint slices can
    /// be issued concurrently. Callers that need counts can use the returned operation stats.
    #[blaze::noalloc]
    pub fn write_positioned_slice(&self, offset: u64, bytes: &[u8]) -> Result<BulkStats, BulkError> {
        check_write_range(offset, bytes.len())?;
        let mut stats = BulkStats::default();
        Self::write_bytes(self.file.fd(), offset, bytes, &mut stats)?;
        Ok(stats)
    }

    #[blaze::noalloc]
    fn write_bytes(fd: Fd, offset: u64, bytes: &[u8], stats: &mut BulkStats) -> Result<(), BulkError> {
        if bytes.is_empty() {
            return Ok(());
        }
        let mut progress = IoProgress::new(BulkOp::WriteFixed, offset, bytes.len());
        while let Some(remaining) = bytes.get(progress.transferred..) {
            let window = remaining.len().min(i32::MAX as usize);
            let Some(chunk) = remaining.get(..window) else {
                break;
            };
            match pwrite(fd, chunk, offset.saturating_add(progress.transferred as u64)) {
                Ok(0) => return Err(progress.exhausted()),
                Ok(count) => {
                    progress.transferred = progress.transferred.saturating_add(count);
                    if progress.transferred == progress.expected {
                        stats.fixed_writes = stats.fixed_writes.saturating_add(1);
                        return Ok(());
                    }
                    if count == window && window < remaining.len() {
                        continue;
                    }
                }
                Err(Errno::Intr | Errno::Again) => {}
                Err(errno) => return Err(BulkError::Os { op: BulkOp::WriteFixed, errno }),
            }
            progress.retry(stats)?;
        }
        Err(progress.exhausted())
    }
}

impl SliceWriter for MacosSliceWriter<'_> {
    #[blaze::noalloc]
    fn prepare_output(&mut self, total_bytes: u64) -> Result<(), BulkError> {
        let Ok(total) = i64::try_from(total_bytes) else {
            return Err(BulkError::InvalidArg {
                op: BulkOp::Preallocate,
                what: "output length exceeds Darwin's signed file offset",
            });
        };
        let fd = self.file.fd();
        let status = stat_fd(fd).map_err(|errno| BulkError::Os { op: BulkOp::Stat, errno })?;
        let length = total.saturating_sub(status.st_size.max(0));
        if length > 0 {
            let mut store = Fstore {
                flags: AllocateFlags::CONTIGUOUS | AllocateFlags::ALL,
                posmode: PosMode::PHYSICAL_END,
                offset: 0,
                length,
                bytes_alloc: 0,
            };
            if preallocate(fd, &mut store).is_err() {
                let mut store = Fstore {
                    flags: AllocateFlags::ALL,
                    posmode: PosMode::PHYSICAL_END,
                    offset: 0,
                    length,
                    bytes_alloc: 0,
                };
                preallocate(fd, &mut store)
                    .map_err(|errno| BulkError::Os { op: BulkOp::Preallocate, errno })?;
            }
        }
        ftruncate(fd, total_bytes).map_err(|errno| BulkError::Os { op: BulkOp::Preallocate, errno })
    }

    #[blaze::noalloc]
    fn write_disjoint_slices(
        &mut self,
        _pool: &mut FixedSlabPool,
        slices: &[DisjointWrite<'_>],
    ) -> Result<u64, BulkError> {
        let total = validate_disjoint_writes(slices)?;
        for slice in slices {
            check_write_range(slice.file_offset, slice.bytes.len())?;
        }
        for slice in slices {
            Self::write_bytes(self.file.fd(), slice.file_offset, slice.bytes, self.stats.get_mut())?;
        }
        Ok(total)
    }

    #[blaze::noalloc]
    fn write_fixed_slices(
        &mut self,
        pool: &FixedSlabPool,
        slices: &[FixedSliceWrite],
    ) -> Result<u64, BulkError> {
        let total = validate_disjoint_fixed_writes(pool, slices)?;
        for slice in slices {
            check_write_range(slice.file_offset, slice.len)?;
        }
        for slice in slices {
            let slot = pool.slot_slice(slice.slot_index)?;
            let end = slice.slot_offset.saturating_add(slice.len);
            let Some(bytes) = slot.get(slice.slot_offset..end) else {
                return Err(BulkError::BufferTooSmall { needed: end, capacity: slot.len() });
            };
            Self::write_bytes(self.file.fd(), slice.file_offset, bytes, self.stats.get_mut())?;
        }
        Ok(total)
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    fn sync_data(&mut self) -> Result<(), BulkError> {
        barrier_fsync(self.file.fd()).map_err(|errno| BulkError::Os { op: BulkOp::SyncData, errno })
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    fn sync_full(&mut self) -> Result<(), BulkError> {
        full_fsync(self.file.fd()).map_err(|errno| BulkError::Os { op: BulkOp::SyncFull, errno })
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    fn stats(&self) -> BulkStats {
        self.stats.get()
    }
}

impl BulkWriter for MacosSliceWriter<'_> {}

/// A directory anchor and cumulative bulk I/O statistics.
pub struct MacosBulkIo {
    dir: Fd,
    stats: BulkStats,
}

impl MacosBulkIo {
    /// Resolve relative paths from the current working directory.
    #[blaze::noalloc]
    pub fn new() -> Self {
        Self::new_at(CWD)
    }

    /// Resolve relative paths from `dir`, which the caller keeps open during operations.
    #[blaze::noalloc]
    pub fn new_at(dir: Fd) -> Self {
        Self { dir, stats: BulkStats::default() }
    }
}

impl Default for MacosBulkIo {
    #[blaze::noalloc]
    fn default() -> Self {
        Self::new()
    }
}

impl BulkIo for MacosBulkIo {
    type Reader<'a> = MacosBulkReader<'a>;
    type Writer<'a> = MacosSliceWriter<'a>;
    type RoMap = SealedRoMap;

    #[blaze::noalloc]
    #[blaze::nopanic]
    fn reader(&mut self) -> Self::Reader<'_> {
        MacosBulkReader { dir: self.dir, stats: Stats::Borrowed(&mut self.stats) }
    }

    #[blaze::noalloc]
    fn open_writer(&mut self, path: &[u8], total_bytes: u64) -> Result<Self::Writer<'_>, BulkError> {
        if i64::try_from(total_bytes).is_err() {
            return Err(BulkError::InvalidArg {
                op: BulkOp::Preallocate,
                what: "output length exceeds Darwin's signed file offset",
            });
        }
        let file = open_output(self.dir, path, OpenFlags::CREATE | OpenFlags::TRUNCATE)?;
        let mut writer = MacosSliceWriter { file, stats: Stats::Borrowed(&mut self.stats) };
        writer.prepare_output(total_bytes)?;
        Ok(writer)
    }

    #[blaze::noalloc]
    unsafe fn open_ro_map(&mut self, path: &[u8]) -> Result<Self::RoMap, BulkError> {
        let mut buffer = [0; UNIX_PATH_BYTES];
        let path = unix_path(path, &mut buffer, 0)?;
        // SAFETY: caller upholds `BulkIo::open_ro_map`'s immutable backing contract.
        unsafe { SealedRoMap::open_at(self.dir, path, &mut self.stats) }
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    fn stats(&self) -> BulkStats {
        self.stats
    }
}

#[blaze::noalloc]
pub(super) fn read_host_file_chunked(
    path: &[u8],
    pool: &mut FixedSlabPool,
    stats: &mut BulkStats,
    on_chunk: &mut impl FnMut(&[u8]),
) -> Result<u64, BulkError> {
    let mut path_buf = [0u8; UNIX_PATH_BYTES];
    let sys_path = unix_path(path, &mut path_buf, 0)?;
    let file = openat(CWD, sys_path, OpenFlags::READ | OpenFlags::CLOSE_ON_EXEC, 0)
        .map_err(|errno| BulkError::Os { op: BulkOp::Open, errno })?;
    let slot = pool.slot_slice_mut(0)?;
    let mut offset = 0u64;
    let mut retries = 0usize;
    loop {
        let window = slot.len().min(i32::MAX as usize);
        let Some(buf) = slot.get_mut(..window) else {
            break;
        };
        match pread(file.fd(), buf, offset) {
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
