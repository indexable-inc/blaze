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

use blaze_own::{AVec, Alloc, cap::Vec};

use crate::par::{ExportRunner, SequentialExportRunner, resize_zero};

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
const PAGE_SHIFT: u8 = 12;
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
    let pages = (code_limit as usize).div_ceil(PAGE);
    (BLOB_HEADER + DIRECTORY_HEADER + identifier.len() + 1 + pages * HASH).next_multiple_of(ALIGNMENT) as u64
}

/// Appends the signature of `file` (every byte of it: `file.len()` is the code limit) to it.
/// `text_len` is `__TEXT`'s file size (it starts at offset 0); `main` marks an executable.
pub fn sign(file: &mut AVec<'_, u8>, identifier: &str, text_len: u64, main: bool) {
    sign_par(file, identifier, text_len, main, &SequentialExportRunner);
}

/// Parallel [`sign`]: hashes every 4 KiB code page in `file[..limit]` across `runner` directly
/// into the pre-allocated `CS_CodeDirectory` hash slots (bit-for-bit identical to [`sign`], Rule 25).
pub fn sign_par<R: ExportRunner>(file: &mut AVec<'_, u8>, identifier: &str, text_len: u64, main: bool, runner: &R) {
    let limit = file.len();
    file.resize(limit + len(identifier, limit as u64) as usize, 0);
    write_signature(file, limit, identifier, text_len, main, runner);
}

pub(crate) fn sign_cap<R: ExportRunner>(
    file: &mut Vec<u8>,
    identifier: &str,
    text_len: u64,
    main: bool,
    runner: &R,
) using alloc: Alloc<'_> {
    let limit = file.len();
    resize_zero(file, limit + len(identifier, limit as u64) as usize);
    write_signature(file, limit, identifier, text_len, main, runner);
}

fn write_signature<R: ExportRunner>(file: &mut [u8], limit: usize, identifier: &str, text_len: u64, main: bool, runner: &R) {
    let pages = limit.div_ceil(PAGE);
    let hashes_at = DIRECTORY_HEADER + identifier.len() + 1;
    let directory_len = hashes_at + pages * HASH;
    let (payload, signature) = file.split_at_mut(limit);
    let (header, tail) = signature.split_at_mut(BLOB_HEADER + DIRECTORY_HEADER);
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
    tail[..identifier.len()].copy_from_slice(identifier.as_bytes());
    if pages == 0 {
        return;
    }
    let hash_offset = identifier.len() + 1;
    let hash_slots = tail[hash_offset..hash_offset + pages * HASH].as_chunks_mut::<HASH>().0;
    runner.for_each_chunk_mut(hash_slots, 32, |first_page, chunk| {
        for (k, slot) in chunk.iter_mut().enumerate() {
            let page = first_page + k;
            let from = page * PAGE;
            let to = (from + PAGE).min(limit);
            *slot = blaze_sha256::digest(&payload[from..to]);
        }
    });
}
