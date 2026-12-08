//! Positioned bulk file I/O on Windows.

use super::{
    BatchReadOutcome, BatchReadReq, BulkError, BulkIo, BulkOp, BulkReader, BulkStats, BulkWriter,
    DisjointWrite, FixedSlabPool, FixedSliceWrite, MAX_SHORT_IO_RETRIES, SealedRoMap, SliceWriter,
    validate_disjoint_fixed_writes, validate_disjoint_writes,
};
use crate::Errno;
use crate::windows::{
    Handle, OwnedHandle, WinError,
    foundation::{GENERIC_READ, GENERIC_WRITE},
    fs::{
        CREATE_ALWAYS, CREATE_NEW, FILE_ATTRIBUTE_NORMAL, FILE_CREATION_DISPOSITION,
        FILE_FLAG_OVERLAPPED, FILE_FLAG_SEQUENTIAL_SCAN,
        FILE_READ_ATTRIBUTES, FILE_READ_DATA, FILE_SHARE_DELETE, FILE_SHARE_READ, FILE_SHARE_WRITE,
        OPEN_EXISTING, PositionedIo, WideCStr, create_file, flush_data_sync, flush_file_buffers,
        get_file_size, read_at, set_end_of_file,
    },
};

#[blaze::noalloc]
pub(super) fn wide_path<'a>(
    path: &[u8],
    buffer: &'a mut [u16; 1024],
    index: usize,
) -> Result<WideCStr<'a>, BulkError> {
    let invalid = BulkError::InvalidPath { index };
    let path = core::str::from_utf8(path).map_err(|_| invalid)?;
    if path.is_empty() {
        return Err(invalid);
    }
    let mut len = 0usize;
    for unit in path.encode_utf16() {
        if unit == 0 {
            return Err(invalid);
        }
        *buffer.get_mut(len).ok_or(invalid)? = unit;
        len = len.wrapping_add(1);
    }
    *buffer.get_mut(len).ok_or(invalid)? = 0;
    WideCStr::new(buffer.get(..=len).ok_or(invalid)?).ok_or(invalid)
}

#[blaze::noalloc]
#[blaze::nopanic]
fn os_error(op: BulkOp, error: WinError) -> BulkError {
    BulkError::Os { op, errno: error.to_errno() }
}

enum Stats<'a> {
    Local(BulkStats),
    Borrowed(&'a mut BulkStats),
}

impl Stats<'_> {
    #[blaze::noalloc]
    #[blaze::nopanic]
    fn get(&self) -> BulkStats {
        match self {
            Self::Local(stats) => *stats,
            Self::Borrowed(stats) => **stats,
        }
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    fn get_mut(&mut self) -> &mut BulkStats {
        match self {
            Self::Local(stats) => stats,
            Self::Borrowed(stats) => stats,
        }
    }
}

#[blaze::noalloc]
#[blaze::nopanic]
fn retry(
    stats: &mut BulkStats,
    retries: &mut usize,
    op: BulkOp,
    offset: u64,
    transferred: usize,
    expected: usize,
) -> Result<(), BulkError> {
    if *retries >= MAX_SHORT_IO_RETRIES {
        return Err(BulkError::ShortIoExhausted { op, offset, transferred, expected });
    }
    *retries = retries.saturating_add(1);
    stats.short_io_retries = stats.short_io_retries.saturating_add(1);
    Ok(())
}

/// Reads files into the caller's slab using synchronous file handles and explicit offsets.
pub struct WindowsBulkReader<'a> {
    stats: Stats<'a>,
}

impl WindowsBulkReader<'static> {
    /// Reads paths relative to the process working directory when they are not absolute.
    #[blaze::noalloc]
    pub fn new() -> Self {
        Self { stats: Stats::Local(BulkStats::default()) }
    }
}

impl Default for WindowsBulkReader<'static> {
    #[blaze::noalloc]
    fn default() -> Self {
        Self::new()
    }
}

impl WindowsBulkReader<'_> {
    #[blaze::noalloc]
    fn read_request(
        &mut self,
        request: &BatchReadReq<'_>,
        index: usize,
        pool: &mut FixedSlabPool,
    ) -> Result<BatchReadOutcome, BulkError> {
        let slot = pool.slot_slice_mut(request.slot_index)?;
        let capacity = slot.len();
        let buffer = slot
            .get_mut(..request.max_bytes)
            .ok_or(BulkError::BufferTooSmall { needed: request.max_bytes, capacity })?;
        let mut path_units = [0; 1024];
        let path = wide_path(request.path, &mut path_units, index)?;
        // The positioned wrappers require synchronous handles. Passing an OVERLAPPED
        // to them supplies the offset without making the operation asynchronous.
        let raw = create_file(
            path,
            FILE_READ_DATA | FILE_READ_ATTRIBUTES,
            FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
            OPEN_EXISTING,
            FILE_ATTRIBUTE_NORMAL | FILE_FLAG_SEQUENTIAL_SCAN,
        )
        .map_err(|error| os_error(BulkOp::Open, error))?;
        // SAFETY: CreateFileW returned a new, open file handle.
        let file = unsafe { OwnedHandle::from_raw(raw) };

        let minimum = request.expected_len.unwrap_or(0).min(buffer.len());
        let stats = self.stats.get_mut();
        let mut retries = 0;
        let mut transferred = 0usize;
        while let Some(remaining) = buffer.get_mut(transferred..) {
            if remaining.is_empty() {
                break;
            }
            // ReadFile's byte count is a DWORD. A full DWORD is a completed window.
            let window = remaining.len().min(u32::MAX as usize);
            match read_at(file.handle(), transferred as u64, remaining).map_err(WinError::to_errno)
            {
                Ok(0) => {
                    if transferred < minimum {
                        return Err(BulkError::ShortIoExhausted {
                            op: BulkOp::ReadFixed,
                            offset: 0,
                            transferred,
                            expected: minimum,
                        });
                    }
                    break;
                }
                Ok(n) => {
                    transferred = transferred.saturating_add(n);
                    if n == window && window < remaining.len() {
                        continue;
                    }
                    if request.expected_len.is_none() && n < remaining.len() {
                        break;
                    }
                    if transferred >= minimum && request.expected_len.is_some() {
                        break;
                    }
                    if n == remaining.len() {
                        break;
                    }
                }
                Err(Errno::Intr | Errno::Again) => {}
                Err(errno) => return Err(BulkError::Os { op: BulkOp::ReadFixed, errno }),
            }
            let expected = request.expected_len.map_or(buffer.len(), |_| minimum);
            retry(stats, &mut retries, BulkOp::ReadFixed, 0, transferred, expected)?;
        }
        let truncated = transferred == request.max_bytes
            && match request.expected_len {
                Some(len) => len > request.max_bytes,
                None => {
                    get_file_size(file.handle()).map_err(|error| os_error(BulkOp::Stat, error))?
                        > request.max_bytes as u64
                }
            };
        stats.fixed_reads = stats.fixed_reads.saturating_add(1);
        Ok(BatchReadOutcome { bytes_read: transferred, truncated })
    }
}

impl BulkReader for WindowsBulkReader<'_> {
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
            if outcome.is_ok() {
                successes = successes.saturating_add(1);
            }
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

/// Writes disjoint ranges using an overlapped handle and explicit offsets.
pub struct WindowsSliceWriter<'a> {
    file: OwnedHandle,
    stats: Stats<'a>,
}

impl WindowsSliceWriter<'static> {
    /// Opens an existing file for writing.
    #[blaze::noalloc]
    pub fn open(path: &[u8]) -> Result<Self, BulkError> {
        let file = open_output(path, OPEN_EXISTING)?;
        Ok(Self { file, stats: Stats::Local(BulkStats::default()) })
    }

    /// Creates a file, truncating an existing file at that path.
    #[blaze::noalloc]
    pub fn create(path: &[u8]) -> Result<Self, BulkError> {
        let file = open_output(path, CREATE_ALWAYS)?;
        Ok(Self { file, stats: Stats::Local(BulkStats::default()) })
    }

    /// Creates a new staging file, refusing to open an existing directory entry.
    #[blaze::noalloc]
    pub fn create_new(path: &[u8]) -> Result<Self, BulkError> {
        let file = open_output(path, CREATE_NEW)?;
        Ok(Self { file, stats: Stats::Local(BulkStats::default()) })
    }
}

#[blaze::noalloc]
fn open_output(
    path: &[u8],
    disposition: FILE_CREATION_DISPOSITION,
) -> Result<OwnedHandle, BulkError> {
    let mut path_units = [0; 1024];
    let path = wide_path(path, &mut path_units, 0)?;
    // GENERIC_WRITE includes FILE_WRITE_DATA and is required for FlushFileBuffers.
    let raw = create_file(
        path,
        GENERIC_READ | GENERIC_WRITE,
        FILE_SHARE_READ | FILE_SHARE_DELETE,
        disposition,
        FILE_ATTRIBUTE_NORMAL | FILE_FLAG_OVERLAPPED,
    )
    .map_err(|error| os_error(BulkOp::Open, error))?;
    // SAFETY: CreateFileW returned a new, open file handle.
    Ok(unsafe { OwnedHandle::from_raw(raw) })
}

#[blaze::noalloc]
#[blaze::nopanic]
fn prepare_len(bytes: u64) -> Result<(), BulkError> {
    if bytes > i64::MAX as u64 {
        return Err(BulkError::InvalidArg {
            op: BulkOp::Preallocate,
            what: "file length exceeds Windows file size limit",
        });
    }
    Ok(())
}

#[blaze::noalloc]
fn write_all(
    file: &OwnedHandle,
    offset: u64,
    bytes: &[u8],
    stats: &mut BulkStats,
) -> Result<(), BulkError> {
    if bytes.is_empty() {
        return Ok(());
    }
    let mut io = PositionedIo::new(file).map_err(|error| os_error(BulkOp::WriteFixed, error))?;
    let mut retries = 0;
    let mut transferred = 0usize;
    while let Some(remaining) = bytes.get(transferred..) {
        if remaining.is_empty() {
            break;
        }
        // The disjoint-slice validators check the end offset before any write.
        let at = offset.wrapping_add(transferred as u64);
        let window = remaining.len().min(u32::MAX as usize);
        match io.write_at(at, remaining).map_err(WinError::to_errno) {
            Ok(0) => {
                return Err(BulkError::ShortIoExhausted {
                    op: BulkOp::WriteFixed,
                    offset,
                    transferred,
                    expected: bytes.len(),
                });
            }
            Ok(n) => {
                transferred = transferred.saturating_add(n);
                if n == window {
                    continue;
                }
            }
            Err(Errno::Intr | Errno::Again) => {}
            Err(errno) => return Err(BulkError::Os { op: BulkOp::WriteFixed, errno }),
        }
        retry(stats, &mut retries, BulkOp::WriteFixed, offset, transferred, bytes.len())?;
    }
    stats.fixed_writes = stats.fixed_writes.saturating_add(1);
    Ok(())
}

impl WindowsSliceWriter<'_> {
    /// Writes a single slice. Concurrent calls may write disjoint ranges of the same file.
    #[blaze::noalloc]
    pub fn write_positioned_slice(&self, offset: u64, bytes: &[u8]) -> Result<BulkStats, BulkError> {
        validate_disjoint_writes(&[DisjointWrite { file_offset: offset, bytes }])?;
        let mut stats = BulkStats::default();
        write_all(&self.file, offset, bytes, &mut stats)?;
        Ok(stats)
    }

    /// Reads an exact slice from the staged image for hashing or signing.
    #[blaze::noalloc]
    pub fn read_positioned_slice(&self, offset: u64, dst: &mut [u8]) -> Result<(), BulkError> {
        let expected = dst.len();
        let end = offset.checked_add(expected as u64);
        if end.is_none_or(|end| end > i64::MAX as u64) {
            return Err(BulkError::InvalidArg { op: BulkOp::ReadFixed, what: "output read range overflows" });
        }
        if dst.is_empty() {
            return Ok(());
        }
        let mut io = PositionedIo::new(&self.file).map_err(|error| os_error(BulkOp::ReadFixed, error))?;
        let mut stats = BulkStats::default();
        let mut retries = 0;
        let mut transferred = 0;
        while transferred < expected {
            let remaining = &mut dst[transferred..];
            let window = remaining.len().min(u32::MAX as usize);
            match io.read_at(offset + transferred as u64, remaining).map_err(WinError::to_errno) {
                Ok(0) => return Err(BulkError::ShortIoExhausted {
                    op: BulkOp::ReadFixed, offset, transferred, expected,
                }),
                Ok(n) => {
                    transferred += n;
                    if n == window {
                        continue;
                    }
                }
                Err(Errno::Intr | Errno::Again) => {}
                Err(errno) => return Err(BulkError::Os { op: BulkOp::ReadFixed, errno }),
            }
            retry(&mut stats, &mut retries, BulkOp::ReadFixed, offset, transferred, expected)?;
        }
        Ok(())
    }
}

impl SliceWriter for WindowsSliceWriter<'_> {
    #[blaze::noalloc]
    fn prepare_output(&mut self, total_bytes: u64) -> Result<(), BulkError> {
        prepare_len(total_bytes)?;
        set_end_of_file(self.file.handle(), total_bytes)
            .map_err(|error| os_error(BulkOp::Preallocate, error))
    }

    #[blaze::noalloc]
    fn write_disjoint_slices(
        &mut self,
        _pool: &mut FixedSlabPool,
        slices: &[DisjointWrite<'_>],
    ) -> Result<u64, BulkError> {
        let total = validate_disjoint_writes(slices)?;
        for slice in slices {
            write_all(&self.file, slice.file_offset, slice.bytes, self.stats.get_mut())?;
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
            let slot = pool.slot_slice(slice.slot_index)?;
            let end = slice.slot_offset.saturating_add(slice.len);
            let bytes = slot
                .get(slice.slot_offset..end)
                .ok_or(BulkError::BufferTooSmall { needed: end, capacity: slot.len() })?;
            write_all(&self.file, slice.file_offset, bytes, self.stats.get_mut())?;
        }
        Ok(total)
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    fn sync_data(&mut self) -> Result<(), BulkError> {
        flush_data_sync(self.file.handle()).map_err(|error| os_error(BulkOp::SyncData, error))
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    fn sync_full(&mut self) -> Result<(), BulkError> {
        flush_file_buffers(self.file.handle()).map_err(|error| os_error(BulkOp::SyncFull, error))
    }

    #[blaze::noalloc]
    #[blaze::nopanic]
    fn stats(&self) -> BulkStats {
        self.stats.get()
    }
}

impl BulkWriter for WindowsSliceWriter<'_> {}

/// Windows readers, writers, and read-only views with shared statistics.
#[derive(Default)]
pub struct WindowsBulkIo {
    stats: BulkStats,
}

impl WindowsBulkIo {
    /// Starts with empty statistics.
    #[blaze::noalloc]
    pub fn new() -> Self {
        Self::default()
    }
}

impl BulkIo for WindowsBulkIo {
    type Reader<'a> = WindowsBulkReader<'a>;
    type Writer<'a> = WindowsSliceWriter<'a>;
    type RoMap = SealedRoMap;

    #[blaze::noalloc]
    #[blaze::nopanic]
    fn reader(&mut self) -> Self::Reader<'_> {
        WindowsBulkReader { stats: Stats::Borrowed(&mut self.stats) }
    }

    #[blaze::noalloc]
    fn open_writer(
        &mut self,
        path: &[u8],
        total_bytes: u64,
    ) -> Result<Self::Writer<'_>, BulkError> {
        prepare_len(total_bytes)?;
        let file = open_output(path, CREATE_ALWAYS)?;
        let mut writer = WindowsSliceWriter { file, stats: Stats::Borrowed(&mut self.stats) };
        writer.prepare_output(total_bytes)?;
        Ok(writer)
    }

    #[blaze::noalloc]
    unsafe fn open_ro_map(&mut self, path: &[u8]) -> Result<Self::RoMap, BulkError> {
        // SAFETY: caller upholds `BulkIo::open_ro_map`'s immutable backing contract.
        unsafe { SealedRoMap::open_path(path, &mut self.stats) }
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
    let mut path_units = [0u16; 1024];
    let wide = wide_path(path, &mut path_units, 0)?;
    let raw = create_file(
        wide,
        FILE_READ_DATA | FILE_READ_ATTRIBUTES,
        FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE,
        OPEN_EXISTING,
        FILE_ATTRIBUTE_NORMAL | FILE_FLAG_SEQUENTIAL_SCAN,
    )
    .map_err(|error| os_error(BulkOp::Open, error))?;
    // SAFETY: `create_file` returned a new owned file handle.
    let file = unsafe { OwnedHandle::from_raw(raw) };
    let slot = pool.slot_slice_mut(0)?;
    let mut offset = 0u64;
    let mut retries = 0usize;
    loop {
        let window = slot.len().min(u32::MAX as usize);
        let Some(buf) = slot.get_mut(..window) else {
            break;
        };
        match read_at(file.handle(), offset, buf).map_err(WinError::to_errno) {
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
