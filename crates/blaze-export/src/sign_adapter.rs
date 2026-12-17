//! Mach-O signing with exporter storage, parallel execution and patch spans.

pub use crate::sign_core::{
    BLOB_HEADER, CODE_DIRECTORY, DIRECTORY_HEADER, HASH, PAGE, SUPER_BLOB, VERSION, len, page_digest,
};
pub(crate) use crate::sign_core::{ALIGNMENT, PAGE_SHIFT, hash_offset, refresh_page};
use crate::sign_core::{hash_page_with_overlay, page_count, signature_header};
use blaze_own::{Alloc, cap::Vec};

use crate::error::ExportError;
use crate::layout::PatchSpan;
use crate::par::{BulkSliceWriter, EmitError, ExportRunner, SequentialExportRunner, for_each_job, usize_to_u64};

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
                // The patch planner has already sorted and checked disjointness.
                // The signer validates every span it receives, so passing the
                // entire suffix would rescan later pages for each dirty page.
                let end = usize_to_u64(start.checked_add(PAGE)?);
                let patches = spans.get(first_span..)?.iter()
                    .take_while(|span| span.file_offset < end)
                    .map(|span| span.ranges());
                hash_page_with_overlay(payload, patches, bytes, start)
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
    let (payload, signature) = crate::bytes::split_mut(file, limit).ok_or_else(invalid)?;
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

#[cfg(test)]
mod tests {
    use super::{BLOB_HEADER, DIRECTORY_HEADER, HASH, PAGE, refresh_page, signature_header, write_signature_into};
    use crate::par::SequentialExportRunner;

    #[test]
    fn writer_rejects_embedded_nul_before_storage_access() {
        use crate::par::{EmitError, MemSliceSink, SliceOutputSink};
        let alloc = blaze_own::testing::heap().alloc();
        with alloc = alloc {
            let mut bytes = blaze_own::cap::Vec::new();
            let mut sink = MemSliceSink::new(&mut bytes, alloc);
            let result = sink.write_slices(0, |writer| {
                let result = super::write_signature_via_writer(writer, 0, "x\0y", 0, true, &SequentialExportRunner);
                assert!(matches!(result, Err(EmitError::Export(crate::error::ExportError::InvalidExportName { .. }))));
                Ok(())
            });
            let Ok(Ok(())) = result else {
                panic!("signature validation failed in memory sink: {result:?}");
            };
            bytes.free();
        }
    }

    #[test]
    fn signature_covers_short_last_page_and_rejects_header_and_padding_changes() -> Result<(), core::num::TryFromIntError> {
        const LIMIT: usize = PAGE + 16;
        let text_len = u64::try_from(PAGE)?;
        let mut image = [0xa5; LIMIT + 176];
        // Three chunks split both 32-byte hashes across workers.
        let runner = crate::tests::ThreadExportRunner::new_forced(3);
        let result = write_signature_into(&mut image, LIMIT, "id", text_len, true, &runner);
        let Ok(()) = result else {
            panic!("failed to sign test image: {result:?}");
        };
        let (code, blob) = image.split_at_mut(LIMIT);
        let Some(hashes) = super::hash_offset(blob, LIMIT, text_len, true) else {
            panic!("missing hashes in signed test image");
        };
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
