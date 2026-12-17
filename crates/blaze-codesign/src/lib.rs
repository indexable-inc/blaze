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

#![no_std]
#![forbid(unsafe_code)]
#![feature(allocator_api, register_tool, custom_inner_attributes)]
#![register_tool(blaze)]
#![blaze::sans_io]
#![deny(blaze::sans_io_core)]
#![deny(blaze::std_use)]
#![deny(blaze::implicit_allocator)]
#![deny(blaze::process_static)]

use core::ops::Range;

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
pub const ALIGNMENT: usize = 16;
pub const PAGE_SHIFT: u8 = 12;
/// The page the directory hashes: 4 KiB whatever the file's segments' pages.
pub const PAGE: usize = 1 << PAGE_SHIFT;
/// The super blob's header (magic, length, count) and its one `CS_BlobIndex`.
pub const BLOB_HEADER: usize = 12 + 8;
/// `CS_CodeDirectory`'s fields through `execSegFlags`.
pub const DIRECTORY_HEADER: usize = 88;

pub fn page_count(limit: usize) -> usize {
    limit / PAGE + usize::from(limit % PAGE != 0)
}

/// SHA-256 digest of a single code page for a `CS_CodeDirectory` slot.
pub fn page_digest(page: &[u8]) -> [u8; HASH] {
    blaze_sha256::digest(page)
}

/// Refresh one CodeDirectory hash in an already validated signature; return its write range.
pub fn refresh_page(image: &mut [u8], code_limit: usize, hash_table: usize, page: usize, page_bytes: usize) -> Option<Range<usize>> {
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

/// Hash one page with sorted, disjoint destination ranges and equal-length
/// replacement ranges. Callers may skip patches ending before the page.
pub fn hash_page_with_overlay(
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
        if dest.end.checked_sub(dest.start)? != source.end.checked_sub(source.start)? {
            return None;
        }
        if dest.end <= start {
            continue;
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

#[cfg(test)]
#[test]
fn overlay_skips_earlier_pages_and_clips_crossing_patch() {
    let payload = [0; PAGE + 3];
    let patches = [Some((0..1, 0..1)), Some((PAGE - 1..PAGE + 2, 1..4))];
    assert_eq!(
        hash_page_with_overlay(&payload, patches.into_iter(), &[1, 2, 3, 4], PAGE),
        Some(page_digest(&[3, 4, 0])),
    );
    let mismatched = core::iter::once(Some((PAGE..PAGE + 1, 0..2)));
    assert_eq!(hash_page_with_overlay(&payload, mismatched, &[1, 2], PAGE), None);
}

pub fn signature_header(limit: usize, identifier_len: usize, text_len: u64, main: bool) -> Option<[u8; BLOB_HEADER + DIRECTORY_HEADER]> {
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
pub fn hash_offset(blob: &[u8], limit: usize, text_len: u64, main: bool) -> Option<usize> {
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
