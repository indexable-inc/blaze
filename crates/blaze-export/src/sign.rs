//! The ad-hoc code signature arm64 macOS demands before it runs a page of a file
//! (`LC_CODE_SIGNATURE`), in the form a linker writes: one `CS_SuperBlob` holding one
//! `CS_CodeDirectory`, the SHA-256 of every 4 KiB page of the file before the signature.
//! Structures and constants: `<kern/cs_blobs.h>` (`CS_SuperBlob`, `CS_BlobIndex`,
//! `CS_CodeDirectory` at version `CS_SUPPORTSEXECSEG` 0x20400, `CSMAGIC_EMBEDDED_SIGNATURE`,
//! `CSMAGIC_CODEDIRECTORY`, `CS_ADHOC`, `CS_LINKER_SIGNED`, `CS_EXECSEG_MAIN_BINARY`,
//! `CS_HASHTYPE_SHA256`); every field is big-endian.
//!
//! No special slots: a linker's signature has no Info.plist, requirements or entitlements
//! (to verify by the run test: macOS starts the file with exactly this directory).

#![forbid(unsafe_code)]

use core::ops::Range;

pub use self::adapter::{sign, sign_par};
pub(crate) use self::adapter::{hash_pages_with_overlay_par, write_signature_into, write_signature_via_writer};

pub const SUPER_BLOB: u32 = 0xFADE_0CC0;
pub const CODE_DIRECTORY: u32 = 0xFADE_0C02;
/// `CS_SUPPORTSEXECSEG`: the directory carries the executable segment's fields.
pub const VERSION: u32 = 0x0002_0400;
const ADHOC: u32 = 0x2;
const LINKER_SIGNED: u32 = 0x2_0000;
const EXECSEG_MAIN_BINARY: u64 = 0x1;
const HASH_SHA256: u8 = 2;
pub const HASH: usize = 32;
/// File alignment of the signature blob and its offset in `LC_CODE_SIGNATURE`.
pub(crate) const ALIGNMENT: usize = 16;
pub(crate) const PAGE_SHIFT: u8 = 12;
/// The page the directory hashes: 4 KiB whatever the file's segments' pages.
pub const PAGE: usize = 1 << PAGE_SHIFT;
/// The super blob's header (magic, length, count) and its one `CS_BlobIndex`.
pub const BLOB_HEADER: usize = 12 + 8;
/// `CS_CodeDirectory`'s fields through `execSegFlags`.
pub const DIRECTORY_HEADER: usize = 88;

fn page_count(limit: usize) -> usize {
    limit / PAGE + usize::from(limit % PAGE != 0)
}

/// SHA-256 digest of a single code page for a `CS_CodeDirectory` slot.
pub fn page_digest(page: &[u8]) -> [u8; HASH] {
    blaze_sha256::digest(page)
}

/// Refresh one CodeDirectory hash in an already validated signature; return its write range.
pub(crate) fn refresh_page(image: &mut [u8], code_limit: usize, hash_table: usize, page: usize, page_bytes: usize) -> Option<Range<usize>> {
    if page_bytes != PAGE || hash_table < code_limit {
        return None;
    }
    let start = page.checked_mul(page_bytes)?;
    let end = start.checked_add(page_bytes)?.min(code_limit);
    if start >= end {
        return None;
    }
    let digest = page_digest(image.get(start..end)?);
    let slot = hash_table.checked_add(page.checked_mul(HASH)?)?;
    let written = slot..slot.checked_add(HASH)?;
    image.get_mut(written.clone())?.copy_from_slice(&digest);
    Some(written)
}

/// How long the signature of a file of `code_limit` bytes before it is, 16-aligned.
pub fn len(identifier: &str, code_limit: u64) -> u64 {
    // At most 2^52 pages and isize::MAX identifier bytes, so even including
    // the fixed header and alignment padding the result fits in u64.
    let wide = |value: usize| {
        let mut bytes = [0u8; 8];
        for (dst, src) in bytes.iter_mut().zip(value.to_le_bytes()) {
            *dst = src;
        }
        u64::from_le_bytes(bytes)
    };
    let page = wide(PAGE);
    let pages = code_limit / page + u64::from(code_limit % page != 0);
    let header = wide(BLOB_HEADER + DIRECTORY_HEADER + 1);
    let mask = wide(ALIGNMENT - 1);
    (header + wide(identifier.len()) + pages * wide(HASH) + mask) & !mask
}

fn hash_page_with_overlay(
    payload: &[u8],
    patches: impl Iterator<Item = Option<(Range<usize>, Range<usize>)>>,
    bytes: &[u8],
    start: usize,
) -> Option<[u8; HASH]> {
    let end = start.checked_add(PAGE)?.min(payload.len());
    if start >= end {
        return None;
    }
    let mut hash = blaze_sha256::Sha256::new();
    let mut cursor = start;
    for patch in patches {
        let (dest, source) = patch?;
        if dest.start >= end {
            break;
        }
        let from = dest.start.max(start);
        let to = dest.end.min(end);
        hash.update(payload.get(cursor..from)?);
        let patch = bytes.get(source)?;
        hash.update(patch.get(from.checked_sub(dest.start)?..to.checked_sub(dest.start)?)?);
        cursor = to;
    }
    hash.update(payload.get(cursor..end)?);
    Some(hash.finish())
}

fn signature_header(limit: usize, identifier_len: usize, text_len: u64, main: bool) -> Option<[u8; BLOB_HEADER + DIRECTORY_HEADER]> {
    if text_len > u64::try_from(limit).ok()? {
        return None;
    }
    let pages = page_count(limit);
    let hashes_at = DIRECTORY_HEADER.checked_add(identifier_len)?.checked_add(1)?;
    let directory_len = hashes_at.checked_add(pages.checked_mul(HASH)?)?;
    let mut header = [0; BLOB_HEADER + DIRECTORY_HEADER];
    let fields = [
        SUPER_BLOB,
        u32::try_from(BLOB_HEADER.checked_add(directory_len)?).ok()?,
        1, // super blob's count
        0, // CSSLOT_CODEDIRECTORY
        u32::try_from(BLOB_HEADER).ok()?,
        CODE_DIRECTORY,
        u32::try_from(directory_len).ok()?,
        VERSION,
        ADHOC | LINKER_SIGNED,
        u32::try_from(hashes_at).ok()?,
        u32::try_from(DIRECTORY_HEADER).ok()?,
        0, // nSpecialSlots
        u32::try_from(pages).ok()?,
        u32::try_from(limit).ok()?,
        u32::from_be_bytes([u8::try_from(HASH).ok()?, HASH_SHA256, 0, PAGE_SHIFT]),
        0, // spare2
        0, // scatterOffset
        0, // teamOffset
        0, // spare3
    ];
    let short_len = fields.len() * 4;
    for (dst, field) in header.get_mut(..short_len)?.chunks_exact_mut(4).zip(fields) {
        dst.copy_from_slice(&field.to_be_bytes());
    }
    let fields = [0, 0, text_len, if main { EXECSEG_MAIN_BINARY } else { 0 }];
    for (dst, field) in header.get_mut(short_len..)?.chunks_exact_mut(8).zip(fields) {
        dst.copy_from_slice(&field.to_be_bytes());
    }
    Some(header)
}

/// Accept only the single ad-hoc CodeDirectory we emit. Reconstruct its fixed fields
/// from the executable layout and bounded identifier size, so even an in-bounds
/// redirect of the hash array cannot overwrite the identifier or another directory.
pub(crate) fn hash_offset(blob: &[u8], limit: usize, text_len: u64, main: bool) -> Option<usize> {
    let header = blob.get(..BLOB_HEADER + DIRECTORY_HEADER)?;
    let offset = usize::try_from(u32::from_be_bytes(header.get(BLOB_HEADER + 16..BLOB_HEADER + 20)?.try_into().ok()?)).ok()?;
    let hashes = BLOB_HEADER.checked_add(offset)?;
    let identifier = blob.get(header.len()..hashes)?.strip_suffix(&[0])?;
    let end = hashes.checked_add(page_count(limit).checked_mul(HASH)?)?;
    if u32::try_from(limit).is_err() || u32::try_from(end).is_err()
        || identifier.contains(&0) || core::str::from_utf8(identifier).is_err()
        || (end.checked_add(ALIGNMENT - 1)? & !(ALIGNMENT - 1)) != blob.len()
        || blob.get(end..)?.iter().any(|&byte| byte != 0)
        || header != signature_header(limit, identifier.len(), text_len, main)?.as_slice()
    {
        return None;
    }
    Some(hashes)
}

// Only the exporter adapter needs a runner, patch spans, storage and allocation.
mod adapter {
    use super::{HASH, PAGE, hash_page_with_overlay, len, page_count, page_digest, signature_header};
    use blaze_own::{Alloc, cap::Vec};

    use super::super::error::ExportError;
    use super::super::layout::PatchSpan;
    use super::super::par::{BulkSliceWriter, EmitError, ExportRunner, SequentialExportRunner, for_each_job, usize_to_u64};

    /// Appends the signature of `file` (every byte of it: `file.len()` is the code limit) to it.
    /// `text_len` is `__TEXT`'s file size (it starts at offset 0); `main` marks an executable.
    /// Returns false without changing the file if the identifier or either 32-bit
    /// LC_CODE_SIGNATURE field is unrepresentable, or the signed size overflows.
    pub fn sign(file: &mut Vec<u8>, identifier: &str, text_len: u64, main: bool) -> bool using alloc: Alloc<'_> {
        matches!(sign_par(file, identifier, text_len, main, &SequentialExportRunner), Ok(true))
    }

    /// Parallel [`sign`]: hashes every 4 KiB code page in `file[..limit]` across `runner` directly
    /// into the pre-allocated `CS_CodeDirectory` hash slots (bit-for-bit identical to [`sign`], Rule 25).
    /// A failed worker leaves the input bytes intact and returns the runner error.
    pub fn sign_par<R: ExportRunner>(
        file: &mut Vec<u8>, identifier: &str, text_len: u64, main: bool, runner: &R,
    ) -> Result<bool, ExportError> using alloc: Alloc<'_> {
        let limit = file.len();
        let size = len(identifier, usize_to_u64(limit));
        if text_len > usize_to_u64(limit) || identifier.as_bytes().contains(&0) || u32::try_from(limit).is_err() || u32::try_from(size).is_err() {
            return Ok(false);
        }
        let Ok(size) = usize::try_from(size) else { return Ok(false) };
        let Some(end) = limit.checked_add(size) else { return Ok(false) };
        if isize::try_from(end).is_err() {
            return Ok(false);
        }
        file.try_resize(end, 0).map_err(|cause| ExportError::Allocation { what: "Mach-O code signature", cause })?;
        if let Err(error) = write_signature_into(file, limit, identifier, text_len, main, runner) {
            file.truncate(limit);
            return Err(error);
        }
        Ok(true)
    }

    /// Hash dirty pages in the supplied order, reading the unchanged bytes from the base image
    /// and the replacement bytes from the sorted, disjoint patch spans.
    pub(crate) fn hash_pages_with_overlay_par<R: ExportRunner>(
        payload: &[u8],
        spans: &[PatchSpan],
        bytes: &[u8],
        pages: &[usize],
        digests: &mut [Option<[u8; HASH]>],
        runner: &R,
    ) -> Result<(), ExportError> {
        if pages.len() != digests.len() {
            return Err(ExportError::TooLarge { what: "patched page digest table", len: usize_to_u64(pages.len()) });
        }
        runner.try_for_each_chunk_mut(digests, 1, |first, chunk| {
            for (index, digest) in chunk.iter_mut().enumerate() {
                *digest = first.checked_add(index).and_then(|i| pages.get(i)).and_then(|&page| {
                    let start = page.checked_mul(PAGE)?;
                    let first_span = spans.partition_point(|span| {
                        span.file_offset.saturating_add(u64::from(span.data_len)) <= usize_to_u64(start)
                    });
                    hash_page_with_overlay(payload, spans.get(first_span..)?.iter().map(|span| span.ranges()), bytes, start)
                });
            }
        }).map_err(|error| ExportError::Runner { what: "hash patched code pages", error })
    }

    fn signature_error(limit: usize) -> ExportError {
        ExportError::TooLarge { what: "Mach-O code signature", len: usize_to_u64(limit) }
    }

    pub(crate) fn write_signature_via_writer<R: ExportRunner, W: BulkSliceWriter + ?Sized>(
        writer: &W, limit: usize, identifier: &str, text_len: u64, main: bool, runner: &R,
    ) -> Result<(), EmitError<W::Error>> using alloc: Alloc<'_> {
        const PAGES_PER_JOB: usize = 16;
        if identifier.as_bytes().contains(&0) {
            return Err(ExportError::InvalidExportName { what: "code signature identifier" }.into());
        }
        let header = signature_header(limit, identifier.len(), text_len, main).ok_or_else(|| signature_error(limit))?;
        let id = limit.checked_add(header.len()).ok_or_else(|| signature_error(limit))?;
        let hash_table = id.checked_add(identifier.len()).and_then(|at| at.checked_add(1))
            .ok_or_else(|| signature_error(limit))?;
        let hash_bytes = page_count(limit).checked_mul(HASH).ok_or_else(|| signature_error(limit))?;
        hash_table.checked_add(hash_bytes).ok_or_else(|| signature_error(limit))?;
        writer.write_slice_at(usize_to_u64(limit), &header).map_err(EmitError::Storage)?;
        writer.write_slice_at(usize_to_u64(id), identifier.as_bytes()).map_err(EmitError::Storage)?;
        let stripe_bytes = PAGES_PER_JOB * PAGE;
        for_each_job(runner, limit / stripe_bytes + usize::from(limit % stripe_bytes != 0), |job| {
            let invalid = || signature_error(limit);
            let start = job.checked_mul(stripe_bytes).ok_or_else(invalid)?;
            let remaining = limit.checked_sub(start).ok_or_else(invalid)?;
            let mut scratch = [0; PAGES_PER_JOB * PAGE];
            let payload = scratch.get_mut(..stripe_bytes.min(remaining)).ok_or_else(invalid)?;
            writer.read_slice_at(usize_to_u64(start), payload).map_err(EmitError::Storage)?;
            let mut hashes = [0; PAGES_PER_JOB * HASH];
            for (page, slot) in payload.chunks(PAGE).zip(hashes.chunks_exact_mut(HASH)) {
                slot.copy_from_slice(&page_digest(page));
            }
            let count = payload.chunks(PAGE).len();
            writer.write_slice_at(
                usize_to_u64(hash_table + (start / PAGE) * HASH),
                hashes.get(..count * HASH).ok_or_else(invalid)?,
            ).map_err(EmitError::Storage)
        })
    }

    pub(crate) fn write_signature_into<R: ExportRunner>(
        file: &mut [u8], limit: usize, identifier: &str, text_len: u64, main: bool, runner: &R,
    ) -> Result<(), ExportError> {
        let invalid = || signature_error(limit);
        let fields = signature_header(limit, identifier.len(), text_len, main).ok_or_else(invalid)?;
        if file.len().checked_sub(limit).map(usize_to_u64) != Some(len(identifier, usize_to_u64(limit)))
            || identifier.as_bytes().contains(&0)
        {
            return Err(invalid());
        }
        // The exact padded size above includes both headers, the NUL, and every slot.
        let (payload, signature) = super::super::bytes::split_mut(file, limit).ok_or_else(invalid)?;
        let id_end = fields.len().checked_add(identifier.len()).ok_or_else(invalid)?;
        let hash_bytes = page_count(limit).checked_mul(HASH).ok_or_else(invalid)?;
        signature.get_mut(..fields.len()).ok_or_else(invalid)?.copy_from_slice(&fields);
        signature.get_mut(fields.len()..id_end).ok_or_else(invalid)?.copy_from_slice(identifier.as_bytes());
        let (nul, slots) = signature.get_mut(id_end..).and_then(|rest| rest.split_first_mut()).ok_or_else(invalid)?;
        *nul = 0;
        slots.get_mut(hash_bytes..).ok_or_else(invalid)?.fill(0);
        let hashes = slots.get_mut(..hash_bytes).ok_or_else(invalid)?;
        if hashes.is_empty() {
            return Ok(());
        }
        runner.try_for_each_chunk_mut(hashes, 32 * HASH, |start, chunk| {
            // A runner may split a digest between two disjoint byte ranges.
            let bytes = payload.chunks(PAGE).skip(start / HASH).flat_map(page_digest).skip(start % HASH);
            for (dst, byte) in chunk.iter_mut().zip(bytes) {
                *dst = byte;
            }
        }).map_err(|error| ExportError::Runner { what: "sign Mach-O code pages", error })
    }
}

#[cfg(test)]
mod tests {
    use super::{BLOB_HEADER, DIRECTORY_HEADER, HASH, PAGE, refresh_page, signature_header, write_signature_into};
    use super::super::par::SequentialExportRunner;

    #[test]
    fn writer_rejects_embedded_nul_before_storage_access() {
        use super::super::par::{EmitError, MemSliceSink, SliceOutputSink};
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut bytes = blaze_own::cap::Vec::new();
            let mut sink = MemSliceSink::new(&mut bytes, alloc);
            sink.write_slices(0, |writer| {
                let result = super::write_signature_via_writer(writer, 0, "x\0y", 0, true, &SequentialExportRunner);
                assert!(matches!(result, Err(EmitError::Export(super::super::error::ExportError::InvalidExportName { .. }))));
                Ok(())
            }).unwrap().unwrap();
            bytes.free();
        }
    }

    #[test]
    fn signature_covers_short_last_page_and_rejects_header_and_padding_changes() -> Result<(), core::num::TryFromIntError> {
        const LIMIT: usize = PAGE + 16;
        let text_len = u64::try_from(PAGE)?;
        let mut image = [0xa5; LIMIT + 176];
        // Three chunks split both 32-byte hashes across workers.
        let runner = super::super::tests::ThreadExportRunner::new_forced(3);
        write_signature_into(&mut image, LIMIT, "id", text_len, true, &runner).unwrap();
        let (code, blob) = image.split_at_mut(LIMIT);
        let hashes = super::hash_offset(blob, LIMIT, text_len, true).unwrap();
        assert_eq!(&blob[hashes..hashes + HASH], &super::page_digest(&code[..PAGE]));
        assert_eq!(&blob[hashes + HASH..hashes + 2 * HASH], &super::page_digest(&code[PAGE..]));
        assert_eq!(super::hash_offset(blob, LIMIT, text_len, false), None);
        for offset in [7, 19, BLOB_HEADER + 7, BLOB_HEADER + 31, BLOB_HEADER + 35, BLOB_HEADER + 39, BLOB_HEADER + 63, blob.len() - 1] {
            blob[offset] ^= 1;
            assert_eq!(super::hash_offset(blob, LIMIT, text_len, true), None);
            blob[offset] ^= 1;
        }
        Ok(())
    }

    #[test]
    fn malformed_signature_ranges_fail_before_writing() {
        assert_eq!(super::page_count(usize::MAX), usize::MAX / PAGE + 1);
        assert_eq!(super::len("", u64::MAX), (1u64 << 57) + 112);
        let mut image = [0xa5; 1 + BLOB_HEADER + DIRECTORY_HEADER + 1 + HASH - 1];
        let original = image;
        for limit in [1, usize::MAX] {
            assert!(write_signature_into(&mut image, limit, "", 1, true, &SequentialExportRunner).is_err());
            assert_eq!(image, original);
        }
        assert!(refresh_page(&mut image, 1, usize::MAX, 0, PAGE).is_none());
        assert!(refresh_page(&mut image, 1, 1, usize::MAX, PAGE).is_none());
        assert_eq!(image, original);
        assert!(signature_header(1, usize::MAX, 1, true).is_none());
    }
}
