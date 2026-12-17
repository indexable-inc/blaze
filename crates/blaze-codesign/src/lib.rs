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
    if page_bytes != PAGE || u32::try_from(code_limit).is_err()
        || hash_table.checked_sub(code_limit)? < BLOB_HEADER + DIRECTORY_HEADER + 1
        || hash_table.checked_add(page_count(code_limit).checked_mul(HASH)?)? > image.len()
    {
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

/// Hash one aligned page with sorted, nonempty, disjoint destination ranges
/// and equal-length replacements. Callers may pass just the intersecting
/// patches. Every supplied range is validated, even beyond the page.
pub fn hash_page_with_overlay(
    payload: &[u8],
    patches: impl Iterator<Item = Option<(Range<usize>, Range<usize>)>>,
    bytes: &[u8],
    start: usize,
) -> Option<[u8; HASH]> {
    let end = start.checked_add(PAGE)?.min(payload.len());
    if start >= end || start % PAGE != 0 || u32::try_from(payload.len()).is_err() {
        return None;
    }
    let mut hash = blaze_sha256::Sha256::new();
    let mut cursor = start;
    let mut previous_end = 0;
    for patch in patches {
        let (dest, source) = patch?;
        let patch = bytes.get(source)?;
        if dest.start < previous_end || dest.end > payload.len() || patch.is_empty()
            || dest.end.checked_sub(dest.start)? != patch.len()
        {
            return None;
        }
        previous_end = dest.end;
        // A later, out-of-order range could still target this page.
        if dest.end > start && dest.start < end {
            let from = dest.start.max(start);
            let to = dest.end.min(end);
            hash.update(payload.get(cursor..from)?);
            hash.update(patch.get(from.checked_sub(dest.start)?..to.checked_sub(dest.start)?)?);
            cursor = to;
        }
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
    let code_limit = u32::try_from(limit).ok()?;
    if text_len > u64::from(code_limit) {
        return None;
    }
    let pages = page_count(limit);
    let hashes_at = DIRECTORY_HEADER.checked_add(identifier_len)?.checked_add(1)?;
    let directory_len = hashes_at.checked_add(pages.checked_mul(HASH)?)?;
    let blob_len = u32::try_from(BLOB_HEADER.checked_add(directory_len)?).ok()?;
    // LC_CODE_SIGNATURE includes alignment padding, the SuperBlob does not.
    if blob_len > u32::MAX - u32::try_from(ALIGNMENT - 1).ok()? {
        return None;
    }
    let mut header = [0u8; BLOB_HEADER + DIRECTORY_HEADER];
    let fields = [
        SUPER_BLOB,
        blob_len,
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
        code_limit,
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
    if (end.checked_add(ALIGNMENT - 1)? & !(ALIGNMENT - 1)) != blob.len()
        || header != signature_header(limit, identifier.len(), text_len, main)?.as_slice()
        || blob.get(end..)?.iter().any(|&byte| byte != 0)
        || identifier.contains(&0) || core::str::from_utf8(identifier).is_err()
    {
        return None;
    }
    Some(hashes)
}

#[cfg(test)]
#[test]
fn overlay_rejects_malformed_ranges_even_outside_the_page() {
    let payload = [0; PAGE + 2];
    let digest = |start, patches: [Option<(Range<usize>, Range<usize>)>; 2]| {
        hash_page_with_overlay(&payload, patches.into_iter(), &[1, 2], start)
    };
    let first = Some((0..1, 0..1));
    let last = Some((PAGE..PAGE + 1, 1..2));
    for invalid in [
        None,
        Some((1..1, 0..0)),
        Some((1..2, 2..3)),
        Some((PAGE..PAGE + 1, 0..2)),
        Some((PAGE + 1..PAGE + 3, 0..2)),
        Some((usize::MAX - 1..usize::MAX, 0..1)),
    ] {
        assert_eq!(digest(0, [first.clone(), invalid]), None);
    }
    assert_eq!(digest(0, [last.clone(), first.clone()]), None);
    assert_eq!(digest(PAGE, [Some((0..2, 0..2)), Some((1..2, 0..1))]), None);
    assert_eq!(digest(1, [first.clone(), last.clone()]), None);
    assert_eq!(digest(usize::MAX, [first, last.clone()]), None);
    assert_eq!(digest(PAGE, [last, Some((PAGE + 1..PAGE + 2, 0..1))]), Some(page_digest(&[2, 1])));
}

#[cfg(test)]
#[test]
fn signature_sizes_include_load_command_padding() -> Result<(), core::num::TryFromIntError> {
    assert_eq!(len("", u64::MAX), (1u64 << 57) + 112);
    assert_eq!(page_count(usize::MAX), usize::MAX / PAGE + 1);
    assert!(signature_header(1, usize::MAX, 1, false).is_none());
    assert!(signature_header(1, 0, 2, false).is_none());
    let max = usize::try_from(u32::MAX)?;
    let longest = (max & !(ALIGNMENT - 1)) - BLOB_HEADER - DIRECTORY_HEADER - 1;
    assert!(signature_header(0, longest, 0, false).is_some());
    assert!(signature_header(0, longest + 1, 0, false).is_none());
    assert!(signature_header(max, 0, 0, true).is_some());
    if let Some(oversize) = max.checked_add(1) {
        assert!(signature_header(oversize, 0, 0, true).is_none());
    }
    Ok(())
}

#[cfg(test)]
#[test]
fn signature_rejects_redirected_fields_and_truncation() {
    const HEADER: usize = BLOB_HEADER + DIRECTORY_HEADER;
    let mut blob = [0; 144];
    if let (Some(dst), Some(header)) = (blob.get_mut(..HEADER), signature_header(1, 0, 1, true)) {
        dst.copy_from_slice(&header);
    }
    assert_eq!(hash_offset(&blob, 1, 1, true), Some(HEADER + 1));
    for end in 0..blob.len() {
        assert_eq!(blob.get(..end).and_then(|bytes| hash_offset(bytes, 1, 1, true)), None);
    }
    for index in (0..=HEADER).chain(HEADER + 1 + HASH..blob.len()) {
        let mut changed = blob;
        if let Some(byte) = changed.get_mut(index) {
            *byte ^= 1;
        }
        assert_eq!(hash_offset(&changed, 1, 1, true), None);
    }
}

#[cfg(test)]
#[test]
fn refresh_requires_complete_table_and_fixed_page_size() {
    const LIMIT: usize = PAGE + 1;
    const TABLE: usize = LIMIT + BLOB_HEADER + DIRECTORY_HEADER + 1;
    let mut image = [0x55; TABLE + 2 * HASH];
    let original = image;
    for size in [0, PAGE - 1, PAGE * 2, usize::MAX] {
        assert_eq!(refresh_page(&mut image, LIMIT, TABLE, 0, size), None);
    }
    for offset in [LIMIT - 1, LIMIT, TABLE - 1, TABLE + 1, usize::MAX] {
        assert_eq!(refresh_page(&mut image, LIMIT, offset, 0, PAGE), None);
    }
    for page in [2, usize::MAX] {
        assert_eq!(refresh_page(&mut image, LIMIT, TABLE, page, PAGE), None);
    }
    assert_eq!(image, original);
    let slot = TABLE + HASH..image.len();
    assert_eq!(refresh_page(&mut image, LIMIT, TABLE, 1, PAGE), Some(slot.clone()));
    assert_eq!(image.get(slot), Some(page_digest(&[0x55]).as_slice()));
}
