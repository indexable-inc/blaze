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

use blaze_own::{Alloc, cap::Vec};

use crate::ExportError;
use crate::layout::PatchSpan;
use crate::par::{BulkSliceWriter, EmitError, ExportRunner, SequentialExportRunner, for_each_job, usize_to_u64};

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

/// SHA-256 digest of a single code page for a `CS_CodeDirectory` slot.
pub fn page_digest(page: &[u8]) -> [u8; HASH] {
    blaze_sha256::digest(page)
}

/// Refresh one CodeDirectory hash in an already validated signature; return its write range.
pub(crate) fn refresh_page(image: &mut [u8], code_limit: usize, hash_table: usize, page: usize, page_bytes: usize) -> core::ops::Range<usize> {
    let start = page * page_bytes;
    let end = (start + page_bytes).min(code_limit);
    let digest = page_digest(&image[start..end]);
    let slot = hash_table + page * HASH;
    let written = slot..slot + HASH;
    image[written.clone()].copy_from_slice(&digest);
    written
}

/// How long the signature of a file of `code_limit` bytes before it is, 16-aligned.
pub fn len(identifier: &str, code_limit: u64) -> u64 {
    let pages = code_limit.div_ceil(usize_to_u64(PAGE));
    let header = usize_to_u64(BLOB_HEADER + DIRECTORY_HEADER + 1);
    (header + usize_to_u64(identifier.len()) + pages * usize_to_u64(HASH)).next_multiple_of(usize_to_u64(ALIGNMENT))
}

/// Appends the signature of `file` (every byte of it: `file.len()` is the code limit) to it.
/// `text_len` is `__TEXT`'s file size (it starts at offset 0); `main` marks an executable.
/// Returns false without changing the file if the identifier or either 32-bit
/// LC_CODE_SIGNATURE field is unrepresentable, or the signed size overflows.
pub fn sign(file: &mut Vec<u8>, identifier: &str, text_len: u64, main: bool) -> bool using alloc: Alloc<'_> {
    sign_par(file, identifier, text_len, main, &SequentialExportRunner)
        .expect("sequential signing has no worker joins")
}

/// Parallel [`sign`]: hashes every 4 KiB code page in `file[..limit]` across `runner` directly
/// into the pre-allocated `CS_CodeDirectory` hash slots (bit-for-bit identical to [`sign`], Rule 25).
/// A failed worker leaves the input bytes intact and returns the runner error.
pub fn sign_par<R: ExportRunner>(
    file: &mut Vec<u8>, identifier: &str, text_len: u64, main: bool, runner: &R,
) -> Result<bool, ExportError> using alloc: Alloc<'_> {
    let limit = file.len();
    let size = len(identifier, usize_to_u64(limit));
    if identifier.as_bytes().contains(&0) || u32::try_from(limit).is_err() || u32::try_from(size).is_err() {
        return Ok(false);
    }
    let Ok(size) = usize::try_from(size) else { return Ok(false) };
    let Some(end) = limit.checked_add(size) else { return Ok(false) };
    if isize::try_from(end).is_err() {
        return Ok(false);
    }
    file.resize(end, 0);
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
    runner.try_for_each_chunk_mut(digests, 1, |first, chunk| {
        for (&page, digest) in pages[first..].iter().zip(chunk) {
            *digest = hash_page_with_overlay(payload, spans, bytes, page);
        }
    }).map_err(|error| ExportError::Runner { what: "hash patched code pages", error })
}

fn hash_page_with_overlay(
    payload: &[u8],
    spans: &[PatchSpan],
    bytes: &[u8],
    page: usize,
) -> Option<[u8; HASH]> {
    let start = page.checked_mul(PAGE)?;
    let end = start.checked_add(PAGE)?.min(payload.len());
    if start >= end {
        return None;
    }
    let first = spans.partition_point(|span| {
        span.file_offset.saturating_add(u64::from(span.data_len)) <= usize_to_u64(start)
    });
    let mut hash = blaze_sha256::Sha256::new();
    let mut cursor = start;
    for &span in &spans[first..] {
        let (dest, source) = span.ranges()?;
        if dest.start >= end {
            break;
        }
        let from = dest.start.max(start);
        let to = dest.end.min(end);
        hash.update(payload.get(cursor..from)?);
        let patch = bytes.get(source)?;
        hash.update(patch.get(from - dest.start..to - dest.start)?);
        cursor = to;
    }
    hash.update(payload.get(cursor..end)?);
    Some(hash.finish())
}

fn signature_header(limit: usize, identifier_len: usize, text_len: u64, main: bool) -> [u8; BLOB_HEADER + DIRECTORY_HEADER] {
    let pages = limit.div_ceil(PAGE);
    let hashes_at = DIRECTORY_HEADER + identifier_len + 1;
    let directory_len = hashes_at + pages * HASH;
    let mut header = [0; BLOB_HEADER + DIRECTORY_HEADER];
    let fields = [
        SUPER_BLOB,
        (BLOB_HEADER + directory_len) as u32,
        1, // super blob's count
        0, // CSSLOT_CODEDIRECTORY
        BLOB_HEADER as u32,
        CODE_DIRECTORY,
        directory_len as u32,
        VERSION,
        ADHOC | LINKER_SIGNED,
        hashes_at as u32,
        DIRECTORY_HEADER as u32,
        0, // nSpecialSlots
        pages as u32,
        limit as u32,
        u32::from_be_bytes([HASH as u8, HASH_SHA256, 0, PAGE_SHIFT]),
        0, // spare2
        0, // scatterOffset
        0, // teamOffset
        0, // spare3
    ];
    let (short_fields, long_fields) = header.split_at_mut(fields.len() * 4);
    for (dst, field) in short_fields.as_chunks_mut::<4>().0.iter_mut().zip(fields) {
        *dst = field.to_be_bytes();
    }
    let fields = [0, 0, text_len, if main { EXECSEG_MAIN_BINARY } else { 0 }];
    for (dst, field) in long_fields.as_chunks_mut::<8>().0.iter_mut().zip(fields) {
        *dst = field.to_be_bytes();
    }
    header
}

/// Accept only the single ad-hoc CodeDirectory we emit. Reconstruct its fixed fields
/// from the executable layout and bounded identifier size, so even an in-bounds
/// redirect of the hash array cannot overwrite the identifier or another directory.
pub(crate) fn executable_hash_offset(blob: &[u8], limit: usize, text_len: u64) -> Option<usize> {
    let header = blob.get(..BLOB_HEADER + DIRECTORY_HEADER)?;
    let offset = usize::try_from(crate::bytes::get_be32(header, BLOB_HEADER + 16)).ok()?;
    let hashes = BLOB_HEADER.checked_add(offset)?;
    let identifier = blob.get(header.len()..hashes)?.strip_suffix(&[0])?;
    let end = hashes.checked_add(limit.div_ceil(PAGE).checked_mul(HASH)?)?;
    if u32::try_from(limit).is_err() || u32::try_from(end).is_err()
        || identifier.contains(&0) || core::str::from_utf8(identifier).is_err()
        || end.checked_next_multiple_of(ALIGNMENT)? != blob.len()
        || blob[end..].iter().any(|&byte| byte != 0)
        || header != signature_header(limit, identifier.len(), text_len, true).as_slice()
    {
        return None;
    }
    Some(hashes)
}

pub(crate) fn write_signature_via_writer<R: ExportRunner, W: BulkSliceWriter + ?Sized>(
    writer: &W, limit: usize, identifier: &str, text_len: u64, main: bool, runner: &R,
) -> Result<(), EmitError<W::Error>> using alloc: Alloc<'_> {
    const PAGES_PER_JOB: usize = 16;
    let header = signature_header(limit, identifier.len(), text_len, main);
    writer.write_slice_at(usize_to_u64(limit), &header).map_err(EmitError::Storage)?;
    writer.write_slice_at(usize_to_u64(limit + header.len()), identifier.as_bytes()).map_err(EmitError::Storage)?;
    let hash_table = limit + header.len() + identifier.len() + 1;
    let stripe_bytes = PAGES_PER_JOB * PAGE;
    for_each_job(runner, limit.div_ceil(stripe_bytes), |job| {
        let start = job * stripe_bytes;
        let mut scratch = [0; PAGES_PER_JOB * PAGE];
        let payload = &mut scratch[..stripe_bytes.min(limit - start)];
        writer.read_slice_at(usize_to_u64(start), payload).map_err(EmitError::Storage)?;
        let mut hashes = [0; PAGES_PER_JOB * HASH];
        for (page, slot) in payload.chunks(PAGE).zip(hashes.chunks_exact_mut(HASH)) {
            slot.copy_from_slice(&page_digest(page));
        }
        let count = payload.len().div_ceil(PAGE);
        writer.write_slice_at(
            usize_to_u64(hash_table + job * PAGES_PER_JOB * HASH),
            &hashes[..count * HASH],
        ).map_err(EmitError::Storage)
    })
}

pub(crate) fn write_signature_into<R: ExportRunner>(
    file: &mut [u8], limit: usize, identifier: &str, text_len: u64, main: bool, runner: &R,
) -> Result<(), ExportError> {
    let pages = limit.div_ceil(PAGE);
    let (payload, signature) = file.split_at_mut(limit);
    let (header, tail) = signature.split_at_mut(BLOB_HEADER + DIRECTORY_HEADER);
    header.copy_from_slice(&signature_header(limit, identifier.len(), text_len, main));
    tail[..identifier.len()].copy_from_slice(identifier.as_bytes());
    if pages == 0 {
        return Ok(());
    }
    let hash_offset = identifier.len() + 1;
    let hash_slots = tail[hash_offset..hash_offset + pages * HASH].as_chunks_mut::<HASH>().0;
    runner.try_for_each_chunk_mut(hash_slots, 32, |first_page, chunk| {
        for (k, slot) in chunk.iter_mut().enumerate() {
            let page = first_page + k;
            let from = page * PAGE;
            let to = (from + PAGE).min(limit);
            *slot = page_digest(&payload[from..to]);
        }
    }).map_err(|error| ExportError::Runner { what: "sign Mach-O code pages", error })
}
