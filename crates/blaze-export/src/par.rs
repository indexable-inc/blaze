//! Parallel execution and sub-phase timing strategy for `blaze-export` (Rule 78:
//! strategy-is-a-type-parameter).
//!
//! Keeps `blaze-export` strictly `#![no_std]`, `#![blaze::sans_io]`, and `#![forbid(unsafe_code)]`
//! while allowing callers (`blaze-cli`) to fan out parallel radix ICF folding, parallel prefix-sum
//! layout, direct-write section copying + relocation patching, parallel BLAKE3 UUID/build-id
//! Merkle hashing, and Mach-O ad-hoc SHA-256 page signing across all host cores with bit-for-bit
//! deterministic output (Rule 25).

use core::convert::Infallible;
use core::sync::atomic::{AtomicU8, Ordering};

use blaze_ids::{Hasher, b3};
use blaze_own::{Alloc, DropWith, LinearGuard, cap::Vec};

use crate::error::{ExportError, RunnerError};

#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub enum BulkIoBackend {
    #[default]
    InMemory,
    LinuxIoUringFixed,
    LinuxPwriteFallback,
    MacosParallelPwrite,
    /// Asynchronous I/O on a handle opened with `FILE_FLAG_OVERLAPPED`.
    WindowsOverlapped,
    WindowsPwriteFallback,
}

impl BulkIoBackend {
    pub const fn name(self) -> &'static str {
        match self {
            Self::InMemory => "in-memory",
            Self::LinuxIoUringFixed => "linux-io-uring-fixed",
            Self::LinuxPwriteFallback => "linux-pwrite-fallback",
            Self::MacosParallelPwrite => "macos-parallel-pwrite",
            Self::WindowsOverlapped => "windows-overlapped",
            Self::WindowsPwriteFallback => "windows-pwrite-fallback",
        }
    }
}

/// Exact offset I/O. Concurrent calls may access disjoint ranges.
pub trait BulkSliceWriter: Sync {
    type Error: Send;

    fn backend(&self) -> BulkIoBackend;
    fn write_slice_at(&self, file_offset: u64, bytes: &[u8]) -> Result<(), Self::Error>;
    fn read_slice_at(&self, file_offset: u64, dst: &mut [u8]) -> Result<(), Self::Error>;
}

/// Provides zero-filled staging storage and publishes it only after successful emission.
pub trait SliceOutputSink {
    type Writer<'w>: BulkSliceWriter<Error = Self::Error> where Self: 'w;
    type Error: Send;

    fn write_slices<R>(
        &mut self,
        len: usize,
        emit: impl FnOnce(&Self::Writer<'_>) -> Result<R, ExportError>,
    ) -> Result<Result<R, ExportError>, Self::Error>;
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SliceOutOfBounds {
    Offset(core::num::TryFromIntError),
    Range,
}

#[derive(Clone, Copy)]
pub struct MemSliceWriter<'a>(&'a [AtomicU8]);

impl MemSliceWriter<'_> {
    fn range(&self, offset: u64, len: usize) -> Result<&[AtomicU8], SliceOutOfBounds> {
        let start = usize::try_from(offset).map_err(SliceOutOfBounds::Offset)?;
        let end = start.checked_add(len).ok_or(SliceOutOfBounds::Range)?;
        self.0.get(start..end).ok_or(SliceOutOfBounds::Range)
    }
}

impl BulkSliceWriter for MemSliceWriter<'_> {
    type Error = SliceOutOfBounds;

    fn backend(&self) -> BulkIoBackend {
        BulkIoBackend::InMemory
    }

    fn write_slice_at(&self, offset: u64, bytes: &[u8]) -> Result<(), Self::Error> {
        for (cell, &byte) in self.range(offset, bytes.len())?.iter().zip(bytes) {
            cell.store(byte, Ordering::Relaxed);
        }
        Ok(())
    }

    fn read_slice_at(&self, offset: u64, dst: &mut [u8]) -> Result<(), Self::Error> {
        let cells = self.range(offset, dst.len())?;
        for (byte, cell) in dst.iter_mut().zip(cells) {
            *byte = cell.load(Ordering::Relaxed);
        }
        Ok(())
    }
}

pub struct MemSliceSink<'a, 'b> {
    bytes: &'b mut Vec<u8>,
    alloc: Alloc<'a>,
}

impl<'a, 'b> MemSliceSink<'a, 'b> {
    pub fn new(bytes: &'b mut Vec<u8>, alloc: Alloc<'a>) -> Self {
        Self { bytes, alloc }
    }
}

impl SliceOutputSink for MemSliceSink<'_, '_> {
    type Writer<'w> = MemSliceWriter<'w> where Self: 'w;
    type Error = SliceOutOfBounds;

    fn write_slices<R>(
        &mut self,
        len: usize,
        emit: impl FnOnce(&Self::Writer<'_>) -> Result<R, ExportError>,
    ) -> Result<Result<R, ExportError>, Self::Error> {
        with alloc = self.alloc {
            let mut cells = match Vec::try_with_capacity(len) {
                Ok(cells) => cells,
                Err(cause) => return Ok(Err(ExportError::Allocation { what: "image staging", cause })),
            };
            for _ in 0..len {
                cells.push(AtomicU8::new(0));
            }
            let result = emit(&MemSliceWriter(cells.as_slice()));
            if result.is_ok() {
                let additional = len.saturating_sub(self.bytes.len());
                if let Err(cause) = self.bytes.try_reserve_exact(additional) {
                    cells.free();
                    return Ok(Err(ExportError::Allocation { what: "published image", cause }));
                }
                self.bytes.clear();
                for cell in cells.iter_mut() {
                    self.bytes.push(*cell.get_mut());
                }
            }
            cells.free();
            Ok(result)
        }
    }
}

pub fn flush_patch_batch_to_writer<W: BulkSliceWriter>(
    writer: &W,
    batch: &crate::PatchBatch<'_>,
) -> Result<(), W::Error> {
    for (offset, bytes) in batch.writes.iter() {
        writer.write_slice_at(offset, bytes)?;
    }
    Ok(())
}

/// Supplies the final image storage without transferring ownership to the exporter.
pub trait ImageSink {
    type Error;

    /// Once storage is ready, calls `write` with exactly `len` zero-initialized bytes.
    /// The inner result reports generation errors. The outer result reports storage errors.
    fn write_image<R>(
        &mut self,
        len: usize,
        write: impl FnOnce(&mut [u8]) -> Result<R, ExportError>,
    ) -> Result<Result<R, ExportError>, Self::Error>;
}

/// An image sink backed by a caller-owned capability vector.
pub struct VecImageSink<'a, 'b> {
    bytes: &'b mut Vec<u8>,
    alloc: Alloc<'a>,
}

impl<'a, 'b> VecImageSink<'a, 'b> {
    pub fn new(bytes: &'b mut Vec<u8>, alloc: Alloc<'a>) -> Self {
        Self { bytes, alloc }
    }
}

impl ImageSink for VecImageSink<'_, '_> {
    type Error = Infallible;

    fn write_image<R>(
        &mut self,
        len: usize,
        write: impl FnOnce(&mut [u8]) -> Result<R, ExportError>,
    ) -> Result<Result<R, ExportError>, Self::Error> {
        with alloc = self.alloc {
            self.bytes.clear();
            if let Err(cause) = self.bytes.try_reserve_exact(len) {
                return Ok(Err(ExportError::Allocation { what: "output image", cause }));
            }
            resize_zero(self.bytes, len);
        }
        let result = write(self.bytes.as_mut_slice());
        if result.is_err() {
            self.bytes.clear();
        }
        Ok(result)
    }
}

pub(crate) enum EmitError<E> {
    Export(ExportError),
    Storage(E),
}

impl<E> From<ExportError> for EmitError<E> {
    fn from(error: ExportError) -> Self {
        Self::Export(error)
    }
}

pub(crate) trait EmitSink {
    type Error: Send;

    fn emit<T>(
        &mut self,
        len: usize,
        emit: impl FnOnce(&mut OutputImage<'_, Self::Error>) -> Result<T, EmitError<Self::Error>>,
    ) -> Result<Result<T, ExportError>, Self::Error>;
}

pub(crate) trait EmitImage {
    type Error;

    fn backend(&self) -> BulkIoBackend;
    fn copy<R: ExportRunner>(&mut self, offset: u64, src: &[u8], runner: &R)
        -> Result<(), EmitError<Self::Error>> using alloc: Alloc<'_>;
    fn read(&self, offset: u64, dst: &mut [u8]) -> Result<(), EmitError<Self::Error>>;
    fn text<R: ExportRunner>(
        &mut self, plan: &crate::layout::TextEmitPlan<'_>, members: &[crate::layout::Member<'_>],
        imports: &[crate::layout::Import<'_>], offset: u64, runner: &R,
    ) -> Result<(), EmitError<Self::Error>> using alloc: Alloc<'_>;
    fn digest<R: ExportRunner>(
        &self, domain: &'static str, seed: &[u8; 32], len: usize, runner: &R,
    ) -> Result<[u8; 32], EmitError<Self::Error>> using alloc: Alloc<'_>;
    fn sign<R: ExportRunner>(&mut self, limit: usize, id: &str, text_len: u64, main: bool, runner: &R)
        -> Result<(), EmitError<Self::Error>> using alloc: Alloc<'_>;
}

pub(crate) struct ContiguousSink<S>(pub S);
pub(crate) struct OffsetSink<S>(pub S);
pub(crate) struct ContiguousImage<'a, E>(&'a mut [u8], core::marker::PhantomData<fn() -> E>);
pub(crate) struct OffsetImage<'a, E>(&'a dyn BulkSliceWriter<Error = E>);

impl<S: ImageSink + ?Sized> ImageSink for &mut S {
    type Error = S::Error;
    fn write_image<T>(&mut self, len: usize, write: impl FnOnce(&mut [u8]) -> Result<T, ExportError>)
        -> Result<Result<T, ExportError>, Self::Error> {
        (**self).write_image(len, write)
    }
}

impl<S: ImageSink> EmitSink for ContiguousSink<S> where S::Error: Send {
    type Error = S::Error;

    fn emit<T>(&mut self, len: usize, emit: impl FnOnce(&mut OutputImage<'_, Self::Error>) -> Result<T, EmitError<Self::Error>>)
        -> Result<Result<T, ExportError>, Self::Error> {
        let mut storage_error = None;
        let result = self.0.write_image(len, |bytes| {
            reject_on_storage_error(emit(&mut OutputImage::Contiguous(ContiguousImage(bytes, core::marker::PhantomData))), &mut storage_error)
        });
        match storage_error {
            Some(error) => Err(error),
            None => result,
        }
    }
}

impl<S: SliceOutputSink> EmitSink for OffsetSink<&mut S> {
    type Error = S::Error;

    fn emit<T>(&mut self, len: usize, emit: impl FnOnce(&mut OutputImage<'_, Self::Error>) -> Result<T, EmitError<Self::Error>>)
        -> Result<Result<T, ExportError>, Self::Error> {
        let mut storage_error = None;
        let result = self.0.write_slices(len, |writer| {
            reject_on_storage_error(emit(&mut OutputImage::Offset(OffsetImage(writer))), &mut storage_error)
        });
        match storage_error {
            Some(error) => Err(error),
            None => result,
        }
    }
}

fn reject_on_storage_error<T, E>(result: Result<T, EmitError<E>>, error: &mut Option<E>) -> Result<T, ExportError> {
    match result {
        Ok(value) => Ok(value),
        Err(EmitError::Export(export)) => Err(export),
        Err(EmitError::Storage(storage)) => {
            *error = Some(storage);
            // Returning an inner error prevents the sink from publishing staging bytes.
            Err(ExportError::TooLarge { what: "aborted image emission", len: 0 })
        }
    }
}

impl<E> EmitImage for ContiguousImage<'_, E> {
    type Error = E;

    fn backend(&self) -> BulkIoBackend { BulkIoBackend::InMemory }

    fn copy<R: ExportRunner>(&mut self, offset: u64, src: &[u8], runner: &R)
        -> Result<(), EmitError<E>> using alloc: Alloc<'_> {
        let range = image_range(offset, src.len())?;
        let dst = self.0.get_mut(range).ok_or_else(|| bad_image_range(offset))?;
        parallel_copy(runner, src, dst)?;
        Ok(())
    }

    fn read(&self, offset: u64, dst: &mut [u8]) -> Result<(), EmitError<E>> {
        let range = image_range(offset, dst.len())?;
        dst.copy_from_slice(self.0.get(range).ok_or_else(|| bad_image_range(offset))?);
        Ok(())
    }

    fn text<R: ExportRunner>(
        &mut self, plan: &crate::layout::TextEmitPlan<'_>, members: &[crate::layout::Member<'_>],
        imports: &[crate::layout::Import<'_>], offset: u64, runner: &R,
    ) -> Result<(), EmitError<E>> using alloc: Alloc<'_> {
        let range = image_range(offset, plan.total_text_len())?;
        let dst = self.0.get_mut(range).ok_or_else(|| bad_image_range(offset))?;
        Ok(plan.emit_into_par(members, imports, dst, runner)?)
    }

    fn digest<R: ExportRunner>(&self, domain: &'static str, seed: &[u8; 32], len: usize, runner: &R)
        -> Result<[u8; 32], EmitError<E>> using alloc: Alloc<'_> {
        let payload = self.0.get(..len).ok_or_else(|| bad_image_range(usize_to_u64(len)))?;
        Ok(parallel_blake3_seeded(domain, seed, payload, runner)?)
    }

    fn sign<R: ExportRunner>(&mut self, limit: usize, id: &str, text_len: u64, main: bool, runner: &R)
        -> Result<(), EmitError<E>> using alloc: Alloc<'_> {
        crate::sign::write_signature_into(self.0, limit, id, text_len, main, runner)?;
        Ok(())
    }
}

impl<E: Send> EmitImage for OffsetImage<'_, E> {
    type Error = E;

    fn backend(&self) -> BulkIoBackend { self.0.backend() }

    fn copy<R: ExportRunner>(&mut self, offset: u64, src: &[u8], runner: &R)
        -> Result<(), EmitError<E>> using alloc: Alloc<'_> {
        parallel_copy_to_writer(self.0, offset, src, runner)
    }

    fn read(&self, offset: u64, dst: &mut [u8]) -> Result<(), EmitError<E>> {
        self.0.read_slice_at(offset, dst).map_err(EmitError::Storage)
    }

    fn text<R: ExportRunner>(
        &mut self, plan: &crate::layout::TextEmitPlan<'_>, members: &[crate::layout::Member<'_>],
        imports: &[crate::layout::Import<'_>], offset: u64, runner: &R,
    ) -> Result<(), EmitError<E>> using alloc: Alloc<'_> {
        plan.emit_into_writer_par(members, imports, offset, self.0, runner)
    }

    fn digest<R: ExportRunner>(&self, domain: &'static str, seed: &[u8; 32], len: usize, runner: &R)
        -> Result<[u8; 32], EmitError<E>> using alloc: Alloc<'_> {
        parallel_blake3_seeded_from_reader(domain, seed, len, self.0, runner)
    }

    fn sign<R: ExportRunner>(&mut self, limit: usize, id: &str, text_len: u64, main: bool, runner: &R)
        -> Result<(), EmitError<E>> using alloc: Alloc<'_> {
        crate::sign::write_signature_via_writer(self.0, limit, id, text_len, main, runner)
    }
}

pub(crate) enum OutputImage<'a, E> {
    Contiguous(ContiguousImage<'a, E>),
    Offset(OffsetImage<'a, E>),
}

impl<E: Send> EmitImage for OutputImage<'_, E> {
    type Error = E;

    fn backend(&self) -> BulkIoBackend {
        match self {
            Self::Contiguous(image) => image.backend(),
            Self::Offset(image) => image.backend(),
        }
    }

    fn copy<R: ExportRunner>(&mut self, offset: u64, src: &[u8], runner: &R)
        -> Result<(), EmitError<E>> using alloc: Alloc<'_> {
        match self {
            Self::Contiguous(image) => image.copy(offset, src, runner),
            Self::Offset(image) => image.copy(offset, src, runner),
        }
    }

    fn read(&self, offset: u64, dst: &mut [u8]) -> Result<(), EmitError<E>> {
        match self {
            Self::Contiguous(image) => image.read(offset, dst),
            Self::Offset(image) => image.read(offset, dst),
        }
    }

    fn text<R: ExportRunner>(
        &mut self, plan: &crate::layout::TextEmitPlan<'_>, members: &[crate::layout::Member<'_>],
        imports: &[crate::layout::Import<'_>], offset: u64, runner: &R,
    ) -> Result<(), EmitError<E>> using alloc: Alloc<'_> {
        match self {
            Self::Contiguous(image) => image.text(plan, members, imports, offset, runner),
            Self::Offset(image) => image.text(plan, members, imports, offset, runner),
        }
    }

    fn digest<R: ExportRunner>(&self, domain: &'static str, seed: &[u8; 32], len: usize, runner: &R)
        -> Result<[u8; 32], EmitError<E>> using alloc: Alloc<'_> {
        match self {
            Self::Contiguous(image) => image.digest(domain, seed, len, runner),
            Self::Offset(image) => image.digest(domain, seed, len, runner),
        }
    }

    fn sign<R: ExportRunner>(&mut self, limit: usize, id: &str, text_len: u64, main: bool, runner: &R)
        -> Result<(), EmitError<E>> using alloc: Alloc<'_> {
        match self {
            Self::Contiguous(image) => image.sign(limit, id, text_len, main, runner),
            Self::Offset(image) => image.sign(limit, id, text_len, main, runner),
        }
    }
}

fn bad_image_range(offset: u64) -> ExportError {
    ExportError::TooLarge { what: "output image range", len: offset }
}

fn image_range(offset: u64, len: usize) -> Result<core::ops::Range<usize>, ExportError> {
    let start = usize::try_from(offset).map_err(|cause| ExportError::Integer { what: "output image range", len: offset, cause })?;
    let end = start.checked_add(len).ok_or_else(|| bad_image_range(offset))?;
    Ok(start..end)
}

pub(crate) fn for_each_job<R: ExportRunner, E: From<ExportError> + Send>(
    runner: &R, jobs: usize, run: impl Fn(usize) -> Result<(), E> + Sync,
) -> Result<(), E> using alloc: Alloc<'_> {
    let outcomes = Vec::try_with_capacity(jobs)
        .map_err(|cause| ExportError::Allocation { what: "image emission jobs", cause })?;
    let mut outcomes = LinearGuard::new(outcomes, move |v| v.drop_with(alloc));
    for _ in 0..jobs {
        outcomes.push(None);
    }
    runner.try_for_each_chunk_mut(outcomes.as_mut_slice(), 1, |start, chunk| {
        for (i, outcome) in chunk.iter_mut().enumerate() {
            let result = run(start + i);
            let failed = result.is_err();
            *outcome = Some(result);
            if failed { break; }
        }
    }).map_err(|error| ExportError::Runner { what: "image emission jobs", error })?;
    outcomes.iter_mut().try_for_each(|outcome| {
        outcome.take().ok_or(ExportError::IncompleteWorker { what: "image emission job" })?
    })
}

fn parallel_copy_to_writer<R: ExportRunner, W: BulkSliceWriter + ?Sized>(
    writer: &W, offset: u64, src: &[u8], runner: &R,
) -> Result<(), EmitError<W::Error>> using alloc: Alloc<'_> {
    const STRIPE: usize = 256 << 10;
    offset.checked_add(usize_to_u64(src.len())).ok_or_else(|| bad_image_range(offset))?;
    if src.len() <= STRIPE {
        return writer.write_slice_at(offset, src).map_err(EmitError::Storage);
    }
    for_each_job(runner, src.len() / STRIPE + usize::from(src.len() % STRIPE != 0), |stripe| {
        let start = stripe.checked_mul(STRIPE).ok_or_else(|| bad_image_range(offset))?;
        let part = src.get(start..start.saturating_add(STRIPE).min(src.len()))
            .ok_or_else(|| bad_image_range(offset))?;
        writer.write_slice_at(offset + usize_to_u64(start), part)
            .map_err(EmitError::Storage)
    })
}

static ZERO_CHUNK: [u8; 65_536] = [0u8; 65_536];

/// Losslessly widens a `usize` (16/32/64-bit) to `u64` without `as` casts or fallible drops.
#[inline]
pub(crate) fn usize_to_u64(v: usize) -> u64 {
    let mut buf = [0u8; 8];
    let src = v.to_le_bytes();
    let n = src.len().min(buf.len());
    if let (Some(dst), Some(part)) = (buf.get_mut(..n), src.get(..n)) {
        dst.copy_from_slice(part);
    }
    u64::from_le_bytes(buf)
}

/// Appends `count` zero bytes to `buf` using bulk 64 KiB `memcpy` chunks.
pub(crate) fn extend_zeros(buf: &mut Vec<u8>, mut count: usize) using alloc: Alloc<'_> {
    if count == 0 {
        return;
    }
    buf.reserve(count);
    while count >= ZERO_CHUNK.len() {
        buf.extend_from_slice(&ZERO_CHUNK);
        count -= ZERO_CHUNK.len();
    }
    if count > 0 {
        if let Some(tail) = ZERO_CHUNK.get(..count) {
            buf.extend_from_slice(tail);
        }
    }
}

/// Fast `memcpy`-backed zero-resize for `Vec<u8>` (avoids `Vec::resize`'s generic
/// byte-by-byte loop over multi-megabyte output buffers while staying 100% `#![forbid(unsafe_code)]`).
pub(crate) fn resize_zero(buf: &mut Vec<u8>, new_len: usize) using alloc: Alloc<'_> {
    if new_len <= buf.len() {
        buf.truncate(new_len);
        return;
    }
    extend_zeros(buf, new_len - buf.len());
}

/// Allocates an exact-size zero-filled byte buffer using bulk `memcpy` chunks.
pub(crate) fn alloc_zeroed(len: usize) -> Result<Vec<u8>, ExportError> using alloc: Alloc<'_> {
    let mut out = Vec::try_with_capacity(len)
        .map_err(|cause| ExportError::Allocation { what: "zeroed text buffer", cause })?;
    resize_zero(&mut out, len);
    Ok(out)
}

/// Copies `src` into `dst[..src.len()]`, fanning out across `runner` in disjoint chunks when `src`
/// is large enough to amortize synchronization.
pub(crate) fn parallel_copy<R: ExportRunner>(runner: &R, src: &[u8], dst: &mut [u8]) -> Result<(), ExportError> {
    const PAR_COPY_MIN_BYTES: usize = 256 << 10;
    let len = src.len();
    let target = dst.get_mut(..len).ok_or_else(|| bad_image_range(usize_to_u64(len)))?;
    if len < PAR_COPY_MIN_BYTES {
        target.copy_from_slice(src);
        return Ok(());
    }
    runner.try_for_each_chunk_mut(target, PAR_COPY_MIN_BYTES, |start, chunk| {
        let end = start + chunk.len();
        if let Some(part) = src.get(start..end) {
            chunk.copy_from_slice(part);
        }
    }).map_err(|error| ExportError::Runner { what: "image copy", error })?;
    Ok(())
}

/// Computes the exact official BLAKE3 derive-key digest of `seed || payload` under `domain`,
/// fanning out independent 256 KiB Merkle subtrees across `runner` via
/// [`b3::SubtreeHasher`] + [`b3::finalize_subtrees_from_context_key`].
///
/// Output bytes are 100% bit-for-bit identical to sequential
/// `Hasher::new(domain).update(seed).update(payload).finish().0` across all worker counts
/// (Rule 25).
pub(crate) fn parallel_blake3_seeded<R: ExportRunner>(
    domain: &'static str,
    seed: &[u8; 32],
    payload: &[u8],
    runner: &R,
) -> Result<[u8; 32], ExportError> using alloc: Alloc<'_> {
    const STRIPE_CHUNKS: u64 = 256;
    const STRIPE_CHUNKS_USIZE: usize = 256;
    const STRIPE_BYTES: usize = STRIPE_CHUNKS_USIZE * b3::CHUNK_LEN;
    let total = seed.len().saturating_add(payload.len());
    if total <= STRIPE_BYTES {
        let mut hasher = Hasher::new(domain);
        hasher.update(seed);
        hasher.update(payload);
        return Ok(hasher.finish().0);
    }
    let ctx_key = b3::context_key(domain);
    let num_stripes = total / STRIPE_BYTES + usize::from(total % STRIPE_BYTES != 0);
    let cvs = Vec::try_from_elem([0u32; 8], num_stripes)
        .map_err(|cause| ExportError::Allocation { what: "BLAKE3 image subtrees", cause })?;
    let mut cvs = LinearGuard::new(cvs, move |v| v.drop_with(alloc));
    runner.try_for_each_chunk_mut(cvs.as_mut_slice(), 1, |start_stripe, chunk| {
        for (k, slot) in chunk.iter_mut().enumerate() {
            let stripe = start_stripe + k;
            let start_chunk = usize_to_u64(stripe).saturating_mul(STRIPE_CHUNKS);
            let mut sub = b3::SubtreeHasher::new_from_context_key(&ctx_key, start_chunk);
            if stripe == 0 {
                sub.update(seed);
                let take = (STRIPE_BYTES - seed.len()).min(payload.len());
                if let Some(head) = payload.get(..take) {
                    sub.update(head);
                }
            } else {
                let lo = stripe.saturating_mul(STRIPE_BYTES).saturating_sub(seed.len());
                let hi = lo.saturating_add(STRIPE_BYTES).min(payload.len());
                if let Some(part) = payload.get(lo..hi) {
                    sub.update(part);
                }
            }
            *slot = sub.finalize_non_root();
        }
    }).map_err(|error| ExportError::Runner { what: "BLAKE3 image digest", error })?;
    let has_tail = total % STRIPE_BYTES != 0;
    let (full_cvs, tail_cv) = if has_tail {
        match cvs.as_slice().split_last() {
            Some((&last, init)) => (init, Some(last)),
            None => (&[][..], None),
        }
    } else {
        (cvs.as_slice(), None)
    };
    let digest = b3::finalize_subtrees_from_context_key(&ctx_key, STRIPE_CHUNKS, full_cvs, tail_cv);
    Ok(digest)
}

fn parallel_blake3_seeded_from_reader<R: ExportRunner, W: BulkSliceWriter + ?Sized>(
    domain: &'static str, seed: &[u8; 32], len: usize, writer: &W, runner: &R,
) -> Result<[u8; 32], EmitError<W::Error>> using alloc: Alloc<'_> {
    const CHUNKS: u64 = 256;
    const STRIPE: usize = 256 * b3::CHUNK_LEN;
    const READ: usize = 16 << 10;
    let total = len.checked_add(seed.len()).ok_or_else(|| bad_image_range(usize_to_u64(len)))?;
    let mut buffer = [0; READ];
    if total <= STRIPE {
        let mut hash = Hasher::new(domain);
        hash.update(seed);
        for start in (0..len).step_by(READ) {
            let bytes = &mut buffer[..READ.min(len - start)];
            writer.read_slice_at(usize_to_u64(start), bytes).map_err(EmitError::Storage)?;
            hash.update(bytes);
        }
        return Ok(hash.finish().0);
    }
    let key = b3::context_key(domain);
    let count = total / STRIPE + usize::from(total % STRIPE != 0);
    let mut outcomes = LinearGuard::new(
        Vec::<Option<Result<[u32; 8], W::Error>>>::try_with_capacity(count)
            .map_err(|cause| ExportError::Allocation { what: "BLAKE3 read outcomes", cause })?,
        move |v| v.drop_with(alloc),
    );
    for _ in 0..count {
        outcomes.push(None);
    }
    runner.try_for_each_chunk_mut(outcomes.as_mut_slice(), 1, |first, chunk| {
        let mut scratch = [0; READ];
        for (i, outcome) in chunk.iter_mut().enumerate() {
            let stripe = first + i;
            *outcome = Some((|| {
                let mut hash = b3::SubtreeHasher::new_from_context_key(&key, usize_to_u64(stripe) * CHUNKS);
                if stripe == 0 {
                    hash.update(seed);
                }
                let lo = (stripe * STRIPE).saturating_sub(seed.len());
                let hi = (stripe * STRIPE).saturating_add(STRIPE).min(total) - seed.len();
                for start in (lo..hi).step_by(READ) {
                    let bytes = &mut scratch[..READ.min(hi - start)];
                    writer.read_slice_at(usize_to_u64(start), bytes)?;
                    hash.update(bytes);
                }
                Ok(hash.finalize_non_root())
            })());
        }
    }).map_err(|error| ExportError::Runner { what: "BLAKE3 image read", error })?;
    let mut cvs = Vec::try_with_capacity(count)
        .map_err(|cause| ExportError::Allocation { what: "BLAKE3 read subtrees", cause })?;
    let result = outcomes.iter_mut().try_for_each(|outcome| {
        let done = outcome.take().ok_or(EmitError::Export(ExportError::IncompleteWorker {
            what: "parallel BLAKE3 image digest",
        }))?;
        cvs.push(done.map_err(EmitError::Storage)?);
        Ok(())
    });
    let digest = result.map(|()| {
        let full = total / STRIPE;
        b3::finalize_subtrees_from_context_key(&key, CHUNKS, &cvs[..full], cvs.get(full).copied())
    });
    cvs.free();
    digest
}

/// 2-pass parallel exclusive prefix sum in `O(N/P + P)` (zero `unsafe`, bit-for-bit identical
/// across worker counts): writes `offsets[i] = sum(values[0..i])` and returns `sum(values[0..n])`.
pub(crate) fn parallel_prefix_sum_u64<R: ExportRunner>(
    values: &[u64],
    offsets: &mut [u64],
    runner: &R,
) -> Result<u64, ExportError> using alloc: Alloc<'_> {
    const BLOCK: usize = 512;
    let n = values.len();
    if offsets.len() < n {
        return Err(bad_image_range(usize_to_u64(n)));
    }
    let overflow = ExportError::TooLarge { what: "image prefix sum", len: u64::MAX };
    if n == 0 {
        return Ok(0);
    }
    if n <= BLOCK * 2 {
        let mut acc = 0u64;
        for (dst, &v) in offsets.iter_mut().zip(values.iter()) {
            *dst = acc;
            acc = acc.checked_add(v).ok_or(overflow)?;
        }
        return Ok(acc);
    }
    let num_blocks = n / BLOCK + usize::from(n % BLOCK != 0);
    let block_totals = Vec::try_from_elem(None::<u64>, num_blocks)
        .map_err(|cause| ExportError::Allocation { what: "prefix sum blocks", cause })?;
    let mut block_totals = LinearGuard::new(block_totals, move |v| v.drop_with(alloc));
    runner.try_for_each_chunk_mut(block_totals.as_mut_slice(), 1, |start_b, chunk| {
        for (k, slot) in chunk.iter_mut().enumerate() {
            let b = start_b + k;
            let lo = b * BLOCK;
            let hi = (lo + BLOCK).min(n);
            *slot = values.get(lo..hi).and_then(|slice| {
                slice.iter().try_fold(0u64, |sum, &v| sum.checked_add(v))
            });
        }
    }).map_err(|error| ExportError::Runner { what: "prefix sum block totals", error })?;
    let mut total = 0u64;
    for slot in block_totals.iter_mut() {
        let v = (*slot).ok_or(overflow)?;
        *slot = Some(total);
        total = total.checked_add(v).ok_or(overflow)?;
    }
    let bases = block_totals.as_slice();
    if let Some(out_slice) = offsets.get_mut(..n) {
        runner.try_for_each_chunk_mut(out_slice, BLOCK, |start, chunk| {
            let mut pos = start;
            let end = start + chunk.len();
            while pos < end {
                let b = pos / BLOCK;
                let block_lo = b * BLOCK;
                let block_hi = (block_lo + BLOCK).min(end);
                let mut acc = bases.get(b).copied().flatten().unwrap_or(0);
                if pos > block_lo {
                    if let Some(lead) = values.get(block_lo..pos) {
                        for &v in lead {
                            acc = acc.saturating_add(v);
                        }
                    }
                }
                for idx in pos..block_hi {
                    if let Some(dst) = chunk.get_mut(idx - start) {
                        *dst = acc;
                    }
                    acc = acc.saturating_add(values.get(idx).copied().unwrap_or(0));
                }
                pos = block_hi;
            }
        }).map_err(|error| ExportError::Runner { what: "prefix sum offsets", error })?;
    }
    Ok(total)
}

/// 2-pass parallel exclusive prefix sum for `usize` counts/offsets in `O(N/P + P)` (zero `unsafe`,
/// bit-for-bit identical across worker counts).
pub(crate) fn parallel_prefix_sum_usize<R: ExportRunner>(
    values: &[usize],
    offsets: &mut [usize],
    runner: &R,
) -> Result<usize, ExportError> using alloc: Alloc<'_> {
    const BLOCK: usize = 512;
    let n = values.len();
    if offsets.len() < n {
        return Err(bad_image_range(usize_to_u64(n)));
    }
    let overflow = ExportError::TooLarge { what: "image prefix sum", len: u64::MAX };
    if n == 0 {
        return Ok(0);
    }
    if n <= BLOCK * 2 {
        let mut acc = 0usize;
        for (dst, &v) in offsets.iter_mut().zip(values.iter()) {
            *dst = acc;
            acc = acc.checked_add(v).ok_or(overflow)?;
        }
        return Ok(acc);
    }
    let num_blocks = n / BLOCK + usize::from(n % BLOCK != 0);
    let block_totals = Vec::try_from_elem(None::<usize>, num_blocks)
        .map_err(|cause| ExportError::Allocation { what: "prefix sum blocks", cause })?;
    let mut block_totals = LinearGuard::new(block_totals, move |v| v.drop_with(alloc));
    runner.try_for_each_chunk_mut(block_totals.as_mut_slice(), 1, |start_b, chunk| {
        for (k, slot) in chunk.iter_mut().enumerate() {
            let b = start_b + k;
            let lo = b * BLOCK;
            let hi = (lo + BLOCK).min(n);
            *slot = values.get(lo..hi).and_then(|slice| {
                slice.iter().try_fold(0usize, |sum, &v| sum.checked_add(v))
            });
        }
    }).map_err(|error| ExportError::Runner { what: "prefix sum block totals", error })?;
    let mut total = 0usize;
    for slot in block_totals.iter_mut() {
        let v = (*slot).ok_or(overflow)?;
        *slot = Some(total);
        total = total.checked_add(v).ok_or(overflow)?;
    }
    let bases = block_totals.as_slice();
    if let Some(out_slice) = offsets.get_mut(..n) {
        runner.try_for_each_chunk_mut(out_slice, BLOCK, |start, chunk| {
            let mut pos = start;
            let end = start + chunk.len();
            while pos < end {
                let b = pos / BLOCK;
                let block_lo = b * BLOCK;
                let block_hi = (block_lo + BLOCK).min(end);
                let mut acc = bases.get(b).copied().flatten().unwrap_or(0);
                if pos > block_lo {
                    if let Some(lead) = values.get(block_lo..pos) {
                        for &v in lead {
                            acc = acc.saturating_add(v);
                        }
                    }
                }
                for idx in pos..block_hi {
                    if let Some(dst) = chunk.get_mut(idx - start) {
                        *dst = acc;
                    }
                    acc = acc.saturating_add(values.get(idx).copied().unwrap_or(0));
                }
                pos = block_hi;
            }
        }).map_err(|error| ExportError::Runner { what: "prefix sum offsets", error })?;
    }
    Ok(total)
}

/// Fine-grained sub-phase wall-clock durations (in nanoseconds) recorded during one
/// [`crate::export_par`] call when the [`ExportRunner`] provides a monotonic clock.
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub struct ExportLinkTimes {
    pub eh_room_ns: u64,
    pub order_ns: u64,
    pub fold_ns: u64,
    pub reloc_ns: u64,
    pub fixups_ns: u64,
    pub eh_sections_ns: u64,
    pub write_ns: u64,
    pub uuid_ns: u64,
    pub sign_ns: u64,
    pub aot_io_backend: BulkIoBackend,
    pub aot_parallel_mmap_atoms: u64,
    pub aot_in_place_patched_atoms: u64,
    pub aot_full_relink_count: u64,
}

/// Strategy trait for parallel slice partitioning and optional monotonic timing inside
/// `blaze-export`.
pub trait ExportRunner {
    /// Applies `f(chunk_start_index, chunk)` across contiguous disjoint chunks covering `out`
    /// exactly once. `min_chunk` is a granularity floor (`>= 1`).
    fn for_each_chunk_mut<T: Send, F>(&self, out: &mut [T], min_chunk: usize, f: F)
    where
        F: Fn(usize, &mut [T]) + Sync;

    /// Splits `buf` at monotonically non-decreasing offsets `splits` (`splits.len() >= 1`,
    /// `splits[0] == 0`, `*splits.last() == buf.len()`) and applies `f(part_idx, part_slice)` to
    /// each of the `splits.len() - 1` disjoint slices, storing the result in `results[part_idx]`.
    fn map_splits_mut<T: Send, R: Send, F>(
        &self,
        buf: &mut [T],
        splits: &[usize],
        results: &mut [Option<R>],
        f: F,
    ) where
        F: Fn(usize, &mut [T]) -> R + Sync;

    /// On error all workers must have stopped borrowing the output. Its contents are invalid.
    fn try_for_each_chunk_mut<T: Send, F>(
        &self, out: &mut [T], min_chunk: usize, f: F,
    ) -> Result<(), RunnerError>
    where
        F: Fn(usize, &mut [T]) + Sync,
    {
        self.for_each_chunk_mut(out, min_chunk, f);
        Ok(())
    }

    /// On error the caller must discard both the buffer and any partial results.
    fn try_map_splits_mut<T: Send, R: Send, F>(
        &self, buf: &mut [T], splits: &[usize], results: &mut [Option<R>], f: F,
    ) -> Result<(), RunnerError>
    where
        F: Fn(usize, &mut [T]) -> R + Sync,
    {
        if splits.first() != Some(&0) || splits.last() != Some(&buf.len())
            || splits.windows(2).any(|w| w[0] > w[1]) || results.len() < splits.len() - 1
        {
            return Err(RunnerError {
                scope: "export", task: "invalid slice partition", kind: crate::RunnerErrorKind::Failed,
            });
        }
        self.map_splits_mut(buf, splits, results, f);
        Ok(())
    }

    /// Returns a monotonic timestamp in nanoseconds, or `0` when timing is disabled.
    fn now_ns(&self) -> u64 {
        0
    }
}

/// Sequential [`ExportRunner`] running every chunk inline on the caller's thread with zero
/// overhead.
#[derive(Clone, Copy, Default, Debug)]
pub struct SequentialExportRunner;

impl ExportRunner for SequentialExportRunner {
    fn for_each_chunk_mut<T: Send, F>(&self, out: &mut [T], _min_chunk: usize, f: F)
    where
        F: Fn(usize, &mut [T]) + Sync,
    {
        if !out.is_empty() {
            f(0, out);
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
        let mut rest = buf;
        let mut prev = 0usize;
        for (part_idx, &end) in splits.iter().skip(1).enumerate() {
            let Some(len) = end.checked_sub(prev) else { return };
            if len > rest.len() { return; }
            let (head, tail) = rest.split_at_mut(len);
            let val = f(part_idx, head);
            if let Some(slot) = results.get_mut(part_idx) {
                *slot = Some(val);
            }
            rest = tail;
            prev = end;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{ExportRunner, SequentialExportRunner, parallel_prefix_sum_u64, parallel_prefix_sum_usize};

    #[test]
    fn invalid_splits_are_rejected_before_dispatch() {
        let mut bytes = [0u8; 4];
        for splits in [[0, 5, 4], [1, 2, 4], [0, 2, 3]] {
            let mut results = [None; 2];
            let result = SequentialExportRunner.try_map_splits_mut(
                &mut bytes, &splits, &mut results, |_, part| part.fill(1),
            );
            assert!(result.is_err());
            assert_eq!(bytes, [0; 4]);
            assert_eq!(results, [None; 2]);
        }
    }

    #[test]
    fn prefix_sum_rejects_overflow_within_and_across_blocks() {
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let runner = SequentialExportRunner;
            let mut values = [0u64; 1025];
            let mut offsets = [0u64; 1025];
            values[0] = u64::MAX;
            values[1024] = 1;
            assert!(parallel_prefix_sum_u64(&values, &mut offsets, &runner).is_err());
            values[1024] = 0;
            values[1] = 1;
            assert!(parallel_prefix_sum_u64(&values, &mut offsets, &runner).is_err());
            assert!(parallel_prefix_sum_usize(&[usize::MAX, 1], &mut [0; 2], &runner).is_err());
        }
    }
}
