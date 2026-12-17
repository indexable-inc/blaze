//! Persistent, incremental, hardware-floor trigram + directory index (`BFX1`) for `bfind`.
//!
//! Pure `#![no_std]`, `#![blaze::sans_io]`, `#![forbid(unsafe_code)]`, explicit allocators (`SharedAlloc`).
//!
//! # Architecture
//! - **Single-pass verified zero-copy view (`IndexView`)**: validates magic, format version,
//!   whole-file SIMD BLAKE3 integrity checksum (rule 74: verify once on load), root hash,
//!   section bounds, and UTF-8 path arenas once on open. Any corruption, truncation, or schema
//!   mismatch returns a typed [`IndexError`] loudly (rule 3: never silently read garbage).
//! - **Flat arenas (zero per-entry heap allocs)**: directories, files, and project buckets are
//!   stored in contiguous little-endian tables + UTF-8 byte arenas sorted lexicographically by
//!   `rel_path`, enabling < 10 ms in-memory path scoring across 500,000+ entries.
//! - **L1-resident 37-symbol ASCII trigram inverted index**: indexes lowercase 3-grams over
//!   `[a-z0-9_]` (`37^3 = 50,653` dense IDs -> 8 KiB L1-cache deduplication bitset, zero
//!   hash-table overhead) stored on disk with packed `u32` keys `(b0 << 16) | (b1 << 8) | b2`
//!   and delta-varint-encoded sorted `u32` file IDs. Files with `> 8,192` distinct trigrams go
//!   into the `always_scan` overflow list so minified blobs never bloat the index.
//! - **Deterministic incremental updates**: remaps unchanged file IDs monotonically without
//!   re-reading unchanged files and 2-way-merges changed postings to produce byte-identical output.

use core::fmt;

use blaze_hash::{FixedState, Map, MapOpts};
use blaze_own::{SharedAlloc, String as OwnString, Vec as OwnVec};
use blaze_search::normalize::for_each_token;

use crate::ignore::FileClass;
use crate::query::{MAX_TERMS, Query, QueryTerm};
use crate::simd_scan::is_likely_binary;
use crate::tokenize::TokenIter;

/// File magic for `bfind` persistent trigram + directory index.
pub const INDEX_MAGIC: [u8; 4] = *b"BFX1";

/// Current binary schema version (v4 indexes folded trigrams for decomposed Unicode).
pub const INDEX_VERSION: u32 = 4;

/// Maximum distinct trigrams indexed per file; files exceeding this go into `always_scan`.
pub const MAX_TRIGRAMS_PER_FILE: usize = 8_192;

/// Alphabet size for indexed trigrams: `0..=9`, `_`, `a..=z` (strict ASCII order!).
pub const TRIGRAM_ALPHABET_LEN: usize = 37;

/// Total distinct dense trigram IDs (`37^3 = 50,653 < u16::MAX`).
pub const TRIGRAM_SPACE: usize = TRIGRAM_ALPHABET_LEN * TRIGRAM_ALPHABET_LEN * TRIGRAM_ALPHABET_LEN;

const BITSET_WORDS: usize = TRIGRAM_SPACE.div_ceil(64); // 792 u64s = 6,336 bytes (fits in L1 cache!)

pub const HEADER_LEN: usize = 144;
/// Cap owned snapshots so a sparse file cannot force an arbitrary heap copy.
pub const MAX_INDEX_BYTES: usize = 1 << 30;
const CHECKSUM_LEN: usize = 32;
/// Trailing footer: `chunk_count: u32` (4 bytes) + `root_digest: [u8; 32]` (32 bytes).
const FOOTER_LEN: usize = 4 + CHECKSUM_LEN;

/// Chunk size (1 MiB) for the 2-level parallelizable BLAKE3 integrity Merkle root.
pub const CHECKSUM_CHUNK_SIZE: usize = 1 << 20;
const BUCKET_ENTRY_LEN: usize = 8;
const DIR_ENTRY_LEN: usize = 24;
const FILE_ENTRY_LEN: usize = 36;
const ALWAYS_SCAN_ENTRY_LEN: usize = 4;
const TRIGRAM_ENTRY_LEN: usize = 20;

const CFG_FLAG_INCLUDE_HIDDEN: u32 = 1 << 0;
const CFG_FLAG_NO_IGNORE: u32 = 1 << 1;

const DIR_FLAG_PROJECT_ROOT: u32 = 1 << 0;

const FILE_FLAG_ALWAYS_SCAN: u8 = 1 << 0;
const FILE_FLAG_CONTENT_INDEXED: u8 = 1 << 1;

const SYM_NONE: u8 = TRIGRAM_ALPHABET_LEN as u8;

/// Strict ASCII-ordered 37-symbol alphabet so `dense_a < dense_b <=> packed_a < packed_b`.
const SYM_TO_BYTE: [u8; TRIGRAM_ALPHABET_LEN] = [
    b'0', b'1', b'2', b'3', b'4', b'5', b'6', b'7', b'8', b'9', b'_', b'a', b'b', b'c', b'd',
    b'e', b'f', b'g', b'h', b'i', b'j', b'k', b'l', b'm', b'n', b'o', b'p', b'q', b'r', b's',
    b't', b'u', b'v', b'w', b'x', b'y', b'z',
];

/// Compile-time lookup table folding ASCII uppercase to lowercase and mapping to `0..37` (or `SYM_NONE`).
const BYTE_TO_SYM: [u8; 256] = {
    let mut table = [SYM_NONE; 256];
    let mut d = 0usize;
    while d < 10 {
        table[(b'0' as usize) + d] = d as u8;
        d += 1;
    }
    table[b'_' as usize] = 10;
    let mut c = 0usize;
    while c < 26 {
        table[(b'a' as usize) + c] = (11 + c) as u8;
        table[(b'A' as usize) + c] = (11 + c) as u8;
        c += 1;
    }
    table
};

/// Packs 3 lowercase ASCII bytes into the wire `u32` trigram key `(b0 << 16) | (b1 << 8) | b2`.
#[inline(always)]
pub const fn pack_trigram(b0: u8, b1: u8, b2: u8) -> u32 {
    ((b0 as u32) << 16) | ((b1 as u32) << 8) | (b2 as u32)
}

/// Converts a dense trigram ID (`0..50,653`) into its packed ASCII `u32` wire key.
#[inline(always)]
pub const fn dense_to_packed(dense: u16) -> u32 {
    let d = dense as usize;
    if d >= TRIGRAM_SPACE {
        return u32::MAX; // Outside the 24-bit packed key domain.
    }
    let s0 = d / (TRIGRAM_ALPHABET_LEN * TRIGRAM_ALPHABET_LEN);
    let rem = d % (TRIGRAM_ALPHABET_LEN * TRIGRAM_ALPHABET_LEN);
    let s1 = rem / TRIGRAM_ALPHABET_LEN;
    let s2 = rem % TRIGRAM_ALPHABET_LEN;
    pack_trigram(SYM_TO_BYTE[s0], SYM_TO_BYTE[s1], SYM_TO_BYTE[s2])
}

/// Converts a packed `u32` wire trigram key back to its dense `u16` ID if in the indexed alphabet.
#[inline(always)]
pub const fn packed_to_dense(packed: u32) -> Option<u16> {
    if packed > 0x00FF_FFFF {
        return None;
    }
    let s0 = BYTE_TO_SYM[((packed >> 16) & 0xFF) as usize];
    let s1 = BYTE_TO_SYM[((packed >> 8) & 0xFF) as usize];
    let s2 = BYTE_TO_SYM[(packed & 0xFF) as usize];
    if s0 >= SYM_NONE || s1 >= SYM_NONE || s2 >= SYM_NONE {
        return None;
    }
    Some((s0 as u16) * (TRIGRAM_ALPHABET_LEN as u16 * TRIGRAM_ALPHABET_LEN as u16) + (s1 as u16) * (TRIGRAM_ALPHABET_LEN as u16) + (s2 as u16))
}

/// Computes the deterministic 2-level BLAKE3 integrity digest over `payload` in `CHECKSUM_CHUNK_SIZE`
/// (1 MiB) chunks so multi-threaded drivers can hash chunks in parallel while single-threaded
/// `#![no_std]` callers verify the exact same 32-byte digest.
pub fn compute_index_checksum(payload: &[u8]) -> [u8; 32] {
    if payload.len() <= CHECKSUM_CHUNK_SIZE {
        return blaze_blake3::hash(payload);
    }
    let mut root = blaze_blake3::Hasher::new();
    for chunk in payload.chunks(CHECKSUM_CHUNK_SIZE) {
        let h = blaze_blake3::hash(chunk);
        root.update(&h);
    }
    root.finalize()
}

/// Combines ordered per-chunk BLAKE3 hashes (each from a `CHECKSUM_CHUNK_SIZE` slice) into the
/// exact same 32-byte digest produced by [`compute_index_checksum`].
pub fn combine_chunk_hashes(chunk_hashes: &[[u8; 32]]) -> [u8; 32] {
    if chunk_hashes.is_empty() {
        return blaze_blake3::hash(&[]);
    }
    if let [only] = chunk_hashes {
        return *only;
    }
    let mut root = blaze_blake3::Hasher::new();
    for h in chunk_hashes.iter() {
        root.update(h);
    }
    root.finalize()
}

/// Combines a flat byte slice of `chunk_count * 32` packed BLAKE3 chunk digests into the exact
/// same 32-byte Merkle root produced by [`combine_chunk_hashes`].
pub fn combine_chunk_table_bytes(chunk_table: &[u8]) -> [u8; 32] {
    if chunk_table.is_empty() {
        return blaze_blake3::hash(&[]);
    }
    if chunk_table.len() == CHECKSUM_LEN {
        let mut out = [0u8; 32];
        out.copy_from_slice(chunk_table);
        return out;
    }
    blaze_blake3::hash(chunk_table)
}

/// Verified Merkle table metadata decoded from the `BFX1` v4 footer + verified chunk 0.
#[derive(Clone, Copy, Debug)]
pub struct MerklePrefixInfo<'buf> {
    pub payload_end: usize,
    pub chunk_count: usize,
    pub meta_end: usize,
    pub meta_chunks: usize,
    pub chunk_table: &'buf [u8],
}

fn check_prefix(bytes: &[u8], file_len: usize) -> Result<(), IndexError> {
    if bytes.len() < HEADER_LEN || file_len < HEADER_LEN + FOOTER_LEN {
        return Err(IndexError::Truncated);
    }

    let magic = *bytes.first_chunk::<4>().ok_or(IndexError::Truncated)?;
    if magic != INDEX_MAGIC {
        return Err(IndexError::BadMagic(magic));
    }

    let version = read_u32_le(bytes, 4)?;
    if version != INDEX_VERSION {
        return Err(IndexError::UnsupportedVersion {
            found: version,
            expected: INDEX_VERSION,
        });
    }

    Ok(())
}

/// Reject impossible section sizes before allocating a file snapshot. The
/// complete snapshot must still pass Merkle and record validation on open.
pub fn validate_index_header(header: &[u8], file_len: usize) -> Result<(), IndexError> {
    check_snapshot_size(file_len)?;
    check_prefix(header, file_len)?;
    let count = read_u32_le(header, 84)? as usize;
    let table_len = count.checked_mul(CHECKSUM_LEN).ok_or(IndexError::Truncated)?;
    let payload_end = (file_len - FOOTER_LEN).checked_sub(table_len).ok_or(IndexError::Truncated)?;
    if payload_end < HEADER_LEN || payload_end.div_ceil(CHECKSUM_CHUNK_SIZE) != count {
        return Err(IndexError::CorruptLayout("chunk count"));
    }
    metadata_end(header, payload_end).map(|_| ())
}

fn check_snapshot_size(size: usize) -> Result<(), IndexError> {
    if size > MAX_INDEX_BYTES {
        return Err(IndexError::CorruptLayout("index exceeds 1 GiB snapshot limit"));
    }
    Ok(())
}

/// Verify the footer, chunk table and first chunk before using section sizes.
pub fn inspect_merkle_prefix(bytes: &[u8]) -> Result<MerklePrefixInfo<'_>, IndexError> {
    check_prefix(bytes, bytes.len())?;
    let footer_start = bytes.len() - FOOTER_LEN;
    let footer_chunk_count = read_u32_le(bytes, footer_start)? as usize;
    let root_digest = bytes.last_chunk::<CHECKSUM_LEN>().ok_or(IndexError::Truncated)?;

    let chunk_table_len = footer_chunk_count
        .checked_mul(CHECKSUM_LEN)
        .ok_or(IndexError::ChecksumMismatch)?;
    if footer_chunk_count == 0 || chunk_table_len > footer_start - HEADER_LEN {
        return Err(IndexError::ChecksumMismatch);
    }

    let payload_end = footer_start - chunk_table_len;
    if payload_end < HEADER_LEN || payload_end.div_ceil(CHECKSUM_CHUNK_SIZE) != footer_chunk_count {
        return Err(IndexError::ChecksumMismatch);
    }

    let chunk_table = bytes.get(payload_end..footer_start).ok_or(IndexError::Truncated)?;
    let computed_root = combine_chunk_table_bytes(chunk_table);
    if &computed_root != root_digest {
        return Err(IndexError::ChecksumMismatch);
    }

    // Verify chunk 0 BEFORE trusting any header field!
    verify_chunk_raw(bytes.get(..payload_end).ok_or(IndexError::Truncated)?, chunk_table, 0)?;

    if read_u32_le(bytes, 84)? as usize != footer_chunk_count {
        return Err(IndexError::CorruptLayout("chunk metadata mismatch"));
    }
    let meta_end = metadata_end(bytes, payload_end)?;
    Ok(MerklePrefixInfo {
        payload_end,
        chunk_count: footer_chunk_count,
        meta_end,
        meta_chunks: meta_end.div_ceil(CHECKSUM_CHUNK_SIZE),
        chunk_table,
    })
}

fn metadata_end(bytes: &[u8], payload_end: usize) -> Result<usize, IndexError> {
    if read_u32_le(bytes, 136)? as usize != CHECKSUM_CHUNK_SIZE {
        return Err(IndexError::CorruptLayout("chunk size"));
    }
    let flags = read_u32_le(bytes, 8)?;
    if flags & !(CFG_FLAG_INCLUDE_HIDDEN | CFG_FLAG_NO_IGNORE) != 0 || read_u32_le(bytes, 140)? != 0 {
        return Err(IndexError::CorruptLayout("unknown header flags"));
    }
    let bucket_count = read_u32_le(bytes, 64)? as usize;
    let dir_count = read_u32_le(bytes, 68)? as usize;
    let file_count = read_u32_le(bytes, 72)? as usize;
    let trigram_count = read_u32_le(bytes, 76)? as usize;
    let always_scan_count = read_u32_le(bytes, 80)? as usize;
    let bucket_bytes_len =
        usize::try_from(read_u64_le(bytes, 104)?).map_err(|_| IndexError::CorruptLayout("bucket_bytes_len"))?;
    let dir_path_bytes_len =
        usize::try_from(read_u64_le(bytes, 112)?).map_err(|_| IndexError::CorruptLayout("dir_path_bytes_len"))?;
    let file_path_bytes_len =
        usize::try_from(read_u64_le(bytes, 120)?).map_err(|_| IndexError::CorruptLayout("file_path_bytes_len"))?;
    let postings_bytes_len =
        usize::try_from(read_u64_le(bytes, 128)?).map_err(|_| IndexError::CorruptLayout("postings_bytes_len"))?;

    let indexed = read_u64_le(bytes, 96)?;
    if trigram_count > TRIGRAM_SPACE || always_scan_count as u64 > indexed || indexed > file_count as u64 {
        return Err(IndexError::CorruptLayout("invalid indexed counts"));
    }
    // Each posting uses at most five bytes, with one ID per eligible file.
    // Both factors are now bounded (u32 file count and 37^3 trigrams).
    let eligible = indexed - always_scan_count as u64;
    if read_u64_le(bytes, 88)? > indexed * u64::from(u32::MAX)
        || bucket_count > dir_count.saturating_add(file_count)
        || (bucket_count == 0 && (dir_count != 0 || file_count != 0))
        || bucket_bytes_len > bucket_count.saturating_mul(usize::from(u16::MAX))
        || dir_count > dir_path_bytes_len || file_count > file_path_bytes_len
        || dir_path_bytes_len > dir_count.saturating_mul(usize::from(u16::MAX))
        || file_path_bytes_len > file_count.saturating_mul(usize::from(u16::MAX))
        || trigram_count > postings_bytes_len
        || postings_bytes_len as u64 > eligible * (trigram_count as u64) * 5
        || u32::try_from(bucket_bytes_len).is_err() || u32::try_from(dir_path_bytes_len).is_err()
        || u32::try_from(file_path_bytes_len).is_err()
    {
        return Err(IndexError::CorruptLayout("invalid table counts"));
    }
    let mut meta_end = HEADER_LEN;
    let sections = [
        bucket_count.checked_mul(BUCKET_ENTRY_LEN),
        Some(bucket_bytes_len),
        dir_count.checked_mul(DIR_ENTRY_LEN),
        Some(dir_path_bytes_len),
        file_count.checked_mul(FILE_ENTRY_LEN),
        Some(file_path_bytes_len),
        always_scan_count.checked_mul(ALWAYS_SCAN_ENTRY_LEN),
        trigram_count.checked_mul(TRIGRAM_ENTRY_LEN),
    ];
    for len_opt in sections {
        let len = len_opt.ok_or(IndexError::CorruptLayout("section length overflow"))?;
        meta_end = meta_end.checked_add(len).ok_or(IndexError::CorruptLayout("meta_end overflow"))?;
    }
    let expected_end = meta_end
        .checked_add(postings_bytes_len)
        .ok_or(IndexError::CorruptLayout("postings end overflow"))?;
    if expected_end != payload_end {
        return Err(IndexError::CorruptLayout("section layout does not match payload_end"));
    }

    Ok(meta_end)
}

/// The index stores slash-separated names relative to its root. Empty paths,
/// absolute paths and traversal components must never reach a filesystem join.
fn validate_relative_path(path: &str, depth: u16) -> Result<(), IndexError> {
    let mut components = 0usize;
    for part in path.split('/') {
        if matches!(part, "" | "." | "..") || part.contains('\0') {
            return Err(IndexError::CorruptLayout("invalid relative path"));
        }
        components += 1;
    }
    if components != usize::from(depth) {
        return Err(IndexError::CorruptLayout("path depth mismatch"));
    }
    Ok(())
}

/// Computes the deterministic 32-byte BLAKE3 hash of a canonical root path.
#[inline]
pub fn hash_root_path(canonical_root_bytes: &[u8]) -> [u8; 32] {
    blaze_blake3::hash(canonical_root_bytes)
}

/// Formats `<blake3(canonical_root)>.bidx` as a lowercase hex filename into an allocated string.
pub fn index_filename_for_hash<'a>(
    root_hash: &[u8; 32],
    alloc: SharedAlloc<'a>,
) -> OwnString<SharedAlloc<'a>> {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = OwnString::new_in(alloc);
    let _ = out.try_reserve(69);
    for &b in root_hash.iter() {
        let _ = out.try_push(HEX[(b >> 4) as usize] as char);
        let _ = out.try_push(HEX[(b & 0x0F) as usize] as char);
    }
    let _ = out.try_push_str(".bidx");
    out
}

/// Typed index validation / serialization failure (rule 3: loud, specific errors).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum IndexError {
    Truncated,
    BadMagic([u8; 4]),
    UnsupportedVersion { found: u32, expected: u32 },
    ChecksumMismatch,
    RootHashMismatch,
    CorruptLayout(&'static str),
    InvalidUtf8(&'static str),
    AllocFailed,
}

impl fmt::Display for IndexError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Truncated => write!(f, "index file is truncated"),
            Self::BadMagic(m) => write!(
                f,
                "invalid index magic [{:#04x}, {:#04x}, {:#04x}, {:#04x}] (expected BFX1)",
                m[0], m[1], m[2], m[3]
            ),
            Self::UnsupportedVersion { found, expected } => {
                write!(f, "unsupported index version {found} (expected {expected})")
            }
            Self::ChecksumMismatch => write!(f, "index BLAKE3 integrity checksum mismatch"),
            Self::RootHashMismatch => write!(f, "index root hash does not match search root"),
            Self::CorruptLayout(detail) => write!(f, "corrupt index layout: {detail}"),
            Self::InvalidUtf8(section) => write!(f, "invalid UTF-8 in index section: {section}"),
            Self::AllocFailed => write!(f, "index allocation failed"),
        }
    }
}

/// Walk configuration parameters baked into an index header.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IndexConfig {
    pub include_hidden: bool,
    pub no_ignore: bool,
    pub max_depth: u32,
    pub max_file_size: u64,
}

impl IndexConfig {
    #[inline]
    pub const fn to_flags(self) -> u32 {
        let mut flags = 0u32;
        if self.include_hidden {
            flags |= CFG_FLAG_INCLUDE_HIDDEN;
        }
        if self.no_ignore {
            flags |= CFG_FLAG_NO_IGNORE;
        }
        flags
    }

    #[inline]
    pub const fn from_parts(flags: u32, max_depth: u32, max_file_size: u64) -> Self {
        Self {
            include_hidden: (flags & CFG_FLAG_INCLUDE_HIDDEN) != 0,
            no_ignore: (flags & CFG_FLAG_NO_IGNORE) != 0,
            max_depth,
            max_file_size,
        }
    }
}

/// Decoded `BFX1` header metadata.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IndexHeader {
    pub version: u32,
    pub config: IndexConfig,
    pub built_at_secs: u64,
    pub root_hash: [u8; 32],
    pub bucket_count: u32,
    pub dir_count: u32,
    pub file_count: u32,
    pub trigram_count: u32,
    pub always_scan_count: u32,
    pub total_doc_len_sum: u64,
    pub total_files_indexed: u64,
}

/// One indexed directory entry borrowed directly from an [`IndexView`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DirRecord<'a> {
    pub rel_path: &'a str,
    pub project_bucket: &'a str,
    pub depth: u16,
    pub is_project_root: bool,
    pub dir_mtime_secs: u64,
}

/// One indexed file entry borrowed directly from an [`IndexView`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FileRecord<'a> {
    pub file_id: u32,
    pub rel_path: &'a str,
    pub project_bucket: &'a str,
    pub depth: u16,
    pub size: u64,
    pub mtime_secs: u64,
    pub file_class: FileClass,
    pub doc_len_approx: u32,
    pub always_scan: bool,
    pub content_indexed: bool,
}

/// Outcome of extracting unique trigrams from one file's content bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExtractOutcome {
    /// File had `<= MAX_TRIGRAMS_PER_FILE` distinct trigrams, all appended to `out`.
    Indexed(usize),
    /// File exceeded `MAX_TRIGRAMS_PER_FILE`; partial trigrams were rolled back and caller should
    /// mark this file as `always_scan`.
    Overflow,
}

/// Reusable L1-cache-resident (8 KiB) deduplicating trigram extractor — zero heap allocations!
pub struct TrigramExtractor {
    bitset: [u64; BITSET_WORDS],
}

impl Default for TrigramExtractor {
    fn default() -> Self {
        Self::new()
    }
}

impl TrigramExtractor {
    pub const fn new() -> Self {
        Self { bitset: [0u64; BITSET_WORDS] }
    }

    /// Extracts all distinct indexed trigrams from `bytes` and appends their dense `u16` IDs to `out`.
    /// Clears only the bits it set so resetting between files takes ~100 ns instead of memset(8 KiB).
    pub fn extract_into(
        &mut self,
        bytes: &[u8],
        out: &mut OwnVec<u16, SharedAlloc<'_>>,
    ) -> ExtractOutcome {
        let start_len = out.len();
        let mut run_len = 0u32;
        let mut s0 = 0u16;
        let mut s1 = 0u16;
        let mut s2 = 0u16;

        for &b in bytes {
            let sym = BYTE_TO_SYM[b as usize];
            if sym < SYM_NONE {
                s0 = s1;
                s1 = s2;
                s2 = sym as u16;
                run_len = run_len.saturating_add(1);
                if run_len >= 3 {
                    let id = s0 * (TRIGRAM_ALPHABET_LEN as u16 * TRIGRAM_ALPHABET_LEN as u16)
                        + s1 * (TRIGRAM_ALPHABET_LEN as u16)
                        + s2;
                    let word = (id >> 6) as usize;
                    let mask = 1u64 << (id & 63);
                    if (self.bitset[word] & mask) == 0 {
                        if out.len() - start_len >= MAX_TRIGRAMS_PER_FILE {
                            self.clear_bits(out.as_slice(), start_len);
                            out.truncate(start_len);
                            return ExtractOutcome::Overflow;
                        }
                        if out.try_push(id).is_err() {
                            self.clear_bits(out.as_slice(), start_len);
                            out.truncate(start_len);
                            return ExtractOutcome::Overflow;
                        }
                        self.bitset[word] |= mask;
                    }
                }
            } else {
                run_len = 0;
            }
        }

        // Cross-script diacritic/ligature folding: if the file contains non-ASCII UTF-8 (e.g. `café`),
        // also index the folded ASCII trigrams (`caf`, `afe`) using `blaze_search::normalize::for_each_token`
        // with zero heap allocations! Pure-ASCII files skip this completely.
        if !bytes.is_ascii() {
            // Match scan_cross_script_utf8 even when unrelated bytes are invalid UTF-8.
            for part in bytes.utf8_chunks() {
                let mut overflow = false;
                for_each_token(part.valid(), |tok, _, _, _| {
                    if overflow || tok.len() < 3 {
                        return;
                    }
                    let mut rlen = 0u32;
                    let mut t0 = 0u16;
                    let mut t1 = 0u16;
                    let mut t2 = 0u16;
                    for &b in tok.as_bytes() {
                        let sym = BYTE_TO_SYM[b as usize];
                        if sym < SYM_NONE {
                            t0 = t1;
                            t1 = t2;
                            t2 = sym as u16;
                            rlen = rlen.saturating_add(1);
                            if rlen >= 3 {
                                let id = t0
                                    * (TRIGRAM_ALPHABET_LEN as u16 * TRIGRAM_ALPHABET_LEN as u16)
                                    + t1 * (TRIGRAM_ALPHABET_LEN as u16)
                                    + t2;
                                let word = (id >> 6) as usize;
                                let mask = 1u64 << (id & 63);
                                if (self.bitset[word] & mask) == 0 {
                                    if out.len() - start_len >= MAX_TRIGRAMS_PER_FILE {
                                        overflow = true;
                                        return;
                                    }
                                    if out.try_push(id).is_err() {
                                        overflow = true;
                                        return;
                                    }
                                    self.bitset[word] |= mask;
                                }
                            }
                        } else {
                            rlen = 0;
                        }
                    }
                });
                if overflow {
                    self.clear_bits(out.as_slice(), start_len);
                    out.truncate(start_len);
                    return ExtractOutcome::Overflow;
                }
            }
        }

        self.clear_bits(out.as_slice(), start_len);
        ExtractOutcome::Indexed(out.len() - start_len)
    }

    #[inline]
    fn clear_bits(&mut self, ids: &[u16], start: usize) {
        for &id in ids.iter().skip(start) {
            self.bitset[(id >> 6) as usize] &= !(1u64 << (id & 63));
        }
    }
}

/// Extracts distinct packed `u32` trigrams from a single lowercase query term.
pub fn extract_term_trigrams<'a>(
    term_lower: &[u8],
    alloc: SharedAlloc<'a>,
) -> OwnVec<u32, SharedAlloc<'a>> {
    let mut out = OwnVec::new_in(alloc);
    push_slice_trigrams(term_lower, &mut out, &mut [0; BITSET_WORDS]);
    out
}

/// Extracts recall-safe packed `u32` trigrams for a [`QueryTerm`].
///
/// For case-insensitive compound identifiers (`ThisIsCool`, `this_is_cool`, `THIS_IS_COOL`,
/// `this-is-cool`), extracts trigrams per identifier sub-token (`this` -> `thi`,`his`;
/// `cool` -> `coo`,`ool`) instead of across CamelCase/separator boundaries so the intersection
/// is a guaranteed 100% superset across ALL naming conventions!
pub fn extract_query_term_trigrams<'a>(
    term: &QueryTerm<'_>,
    case_sensitive: bool,
    alloc: SharedAlloc<'a>,
) -> OwnVec<u32, SharedAlloc<'a>> {
    if !case_sensitive && term.is_compound_ident {
        let mut out = OwnVec::new_in(alloc);
        let raw = term.bytes_raw();
        let mut seen = [0; BITSET_WORDS];
        for sp in TokenIter::new(raw) {
            push_slice_trigrams(sp.slice(raw), &mut out, &mut seen);
        }
        return out;
    }
    extract_term_trigrams(term.bytes_lower(), alloc)
}

fn push_slice_trigrams(bytes: &[u8], out: &mut OwnVec<u32, SharedAlloc<'_>>, seen: &mut [u64; BITSET_WORDS]) {
    if bytes.len() < 3 {
        return;
    }
    for win in bytes.windows(3) {
        let &[b0, b1, b2] = win else { return };
        let s0 = BYTE_TO_SYM[b0 as usize];
        let s1 = BYTE_TO_SYM[b1 as usize];
        let s2 = BYTE_TO_SYM[b2 as usize];
        if s0 < SYM_NONE && s1 < SYM_NONE && s2 < SYM_NONE {
            let id = (usize::from(s0) * TRIGRAM_ALPHABET_LEN + usize::from(s1)) * TRIGRAM_ALPHABET_LEN
                + usize::from(s2);
            let word = &mut seen[id >> 6];
            let mask = 1u64 << (id & 63);
            if *word & mask == 0 {
                *word |= mask;
                let _ = out.try_push(dense_to_packed(id as u16));
            }
        }
    }
}

// ============================================================================
// Zero-copy verified view (`IndexView`)
// ============================================================================

/// Zero-copy verified reader over a `BFX1` byte buffer (zero allocations on open!).
///
/// Supports both full verification (`IndexView::open`) and on-demand per-1-MiB-chunk Merkle
/// verification (`IndexView::open_lazy` / `IndexView::open_with_preverified_chunks`), where the
/// root digest over the chunk table + header + metadata/trigram tables are verified ONCE on open,
/// and untouched posting chunks are verified on demand via [`IndexView::lookup_trigram_verified`]
/// before any posting bytes are decoded (zero unverified reads, rule 74).
#[derive(Clone, Copy, Debug)]
pub struct IndexView<'buf> {
    header: IndexHeader,
    raw_payload: &'buf [u8],
    chunk_table: &'buf [u8],
    chunk_count: usize,
    postings_file_offset: usize,
    meta_verified_chunks: usize,
    fully_verified: bool,
    bucket_entries: &'buf [u8],
    bucket_str: &'buf str,
    dir_entries: &'buf [u8],
    dir_path_str: &'buf str,
    file_entries: &'buf [u8],
    file_path_str: &'buf str,
    always_scan_bytes: &'buf [u8],
    trigram_table: &'buf [u8],
    postings_bytes: &'buf [u8],
}

impl<'buf> IndexView<'buf> {
    /// Opens and FULLY verifies a `BFX1` v4 index buffer ONCE (magic, version, Merkle root over
    /// chunk table, EVERY 1-MiB chunk digest, optional root hash, section bounds, and UTF-8 arenas).
    pub fn open(
        bytes: &'buf [u8],
        expected_root_hash: Option<[u8; 32]>,
    ) -> Result<Self, IndexError> {
        let info = inspect_merkle_prefix(bytes)?;
        Self::open_after_prefix(bytes, info, expected_root_hash, 1, true)
    }

    /// Opens a `BFX1` v4 index buffer with on-demand per-1-MiB-chunk Merkle verification:
    /// verifies the Merkle root over the chunk table + chunks `0..meta_chunks` (header, buckets,
    /// dirs, files, always_scan, trigram_table) ONCE on open, deferring untouched posting chunks
    /// to [`Self::lookup_trigram_verified`] / [`Self::verify_posting_range`].
    pub fn open_lazy(
        bytes: &'buf [u8],
        expected_root_hash: Option<[u8; 32]>,
    ) -> Result<Self, IndexError> {
        let info = inspect_merkle_prefix(bytes)?;
        Self::open_after_prefix(bytes, info, expected_root_hash, 1, false)
    }

    /// Opens a `BFX1` v4 index buffer after a parallel driver has already called
    /// [`inspect_merkle_prefix`] and verified chunks `1..preverified_prefix_chunks` in parallel
    /// against `info.chunk_table`. Any remaining unverified metadata chunks (or all chunks if
    /// `fully_verified == true`) are verified before returning.
    pub fn open_with_preverified_chunks(
        bytes: &'buf [u8],
        info: MerklePrefixInfo<'buf>,
        expected_root_hash: Option<[u8; 32]>,
        preverified_prefix_chunks: usize,
        fully_verified: bool,
    ) -> Result<Self, IndexError> {
        let checked = inspect_merkle_prefix(bytes)?;
        if !core::ptr::eq(info.chunk_table, checked.chunk_table)
            || info.payload_end != checked.payload_end
            || info.chunk_count != checked.chunk_count
            || info.meta_end != checked.meta_end
            || info.meta_chunks != checked.meta_chunks
            || preverified_prefix_chunks > checked.chunk_count
        {
            return Err(IndexError::CorruptLayout("preverified prefix mismatch"));
        }
        Self::open_after_prefix(bytes, checked, expected_root_hash, preverified_prefix_chunks, fully_verified)
    }

    fn open_after_prefix(
        bytes: &'buf [u8],
        info: MerklePrefixInfo<'buf>,
        expected_root_hash: Option<[u8; 32]>,
        preverified_prefix_chunks: usize,
        fully_verified: bool,
    ) -> Result<Self, IndexError> {
        let payload_end = info.payload_end;
        let raw_payload = bytes.get(..payload_end).ok_or(IndexError::Truncated)?;
        if raw_payload.len() < HEADER_LEN {
            return Err(IndexError::Truncated);
        }

        // Verify any metadata chunks not already verified in parallel by the caller BEFORE reading
        // bucket/dir/file/trigram sections (chunk 0 is already verified by `inspect_merkle_prefix`).
        let verify_start = preverified_prefix_chunks.max(1);
        let verify_end = if fully_verified { info.chunk_count } else { info.meta_chunks };
        for c in verify_start..verify_end {
            verify_chunk_raw(raw_payload, info.chunk_table, c)?;
        }

        let version = read_u32_le(bytes, 4)?;
        let config_flags = read_u32_le(bytes, 8)?;
        let max_depth = read_u32_le(bytes, 12)?;
        let max_file_size = read_u64_le(bytes, 16)?;
        let built_at_secs = read_u64_le(bytes, 24)?;
        let mut root_hash = [0u8; 32];
        root_hash.copy_from_slice(bytes.get(32..64).ok_or(IndexError::Truncated)?);

        if let Some(exp) = expected_root_hash {
            if root_hash != exp {
                return Err(IndexError::RootHashMismatch);
            }
        }

        let bucket_count = read_u32_le(bytes, 64)?;
        let dir_count = read_u32_le(bytes, 68)?;
        let file_count = read_u32_le(bytes, 72)?;
        let trigram_count = read_u32_le(bytes, 76)?;
        let always_scan_count = read_u32_le(bytes, 80)?;
        let total_doc_len_sum = read_u64_le(bytes, 88)?;
        let total_files_indexed = read_u64_le(bytes, 96)?;
        let bucket_bytes_len =
            usize::try_from(read_u64_le(bytes, 104)?).map_err(|_| IndexError::CorruptLayout("bucket_bytes_len"))?;
        let dir_path_bytes_len =
            usize::try_from(read_u64_le(bytes, 112)?).map_err(|_| IndexError::CorruptLayout("dir_path_bytes_len"))?;
        let file_path_bytes_len =
            usize::try_from(read_u64_le(bytes, 120)?).map_err(|_| IndexError::CorruptLayout("file_path_bytes_len"))?;
        let postings_bytes_len =
            usize::try_from(read_u64_le(bytes, 128)?).map_err(|_| IndexError::CorruptLayout("postings_bytes_len"))?;

        let mut cursor = HEADER_LEN;
        let bucket_entries = take_section(
            bytes,
            &mut cursor,
            (bucket_count as usize)
                .checked_mul(BUCKET_ENTRY_LEN)
                .ok_or(IndexError::CorruptLayout("bucket_entries overflow"))?,
            payload_end,
            "bucket_entries",
        )?;
        let bucket_bytes = take_section(bytes, &mut cursor, bucket_bytes_len, payload_end, "bucket_bytes")?;
        let dir_entries = take_section(
            bytes,
            &mut cursor,
            (dir_count as usize)
                .checked_mul(DIR_ENTRY_LEN)
                .ok_or(IndexError::CorruptLayout("dir_entries overflow"))?,
            payload_end,
            "dir_entries",
        )?;
        let dir_path_bytes = take_section(bytes, &mut cursor, dir_path_bytes_len, payload_end, "dir_path_bytes")?;
        let file_entries = take_section(
            bytes,
            &mut cursor,
            (file_count as usize)
                .checked_mul(FILE_ENTRY_LEN)
                .ok_or(IndexError::CorruptLayout("file_entries overflow"))?,
            payload_end,
            "file_entries",
        )?;
        let file_path_bytes = take_section(bytes, &mut cursor, file_path_bytes_len, payload_end, "file_path_bytes")?;
        let always_scan_bytes = take_section(
            bytes,
            &mut cursor,
            (always_scan_count as usize)
                .checked_mul(ALWAYS_SCAN_ENTRY_LEN)
                .ok_or(IndexError::CorruptLayout("always_scan overflow"))?,
            payload_end,
            "always_scan",
        )?;
        let trigram_table = take_section(
            bytes,
            &mut cursor,
            (trigram_count as usize)
                .checked_mul(TRIGRAM_ENTRY_LEN)
                .ok_or(IndexError::CorruptLayout("trigram_table overflow"))?,
            payload_end,
            "trigram_table",
        )?;
        let postings_file_offset = cursor;
        let postings_bytes = take_section(bytes, &mut cursor, postings_bytes_len, payload_end, "postings_bytes")?;

        if cursor != payload_end {
            return Err(IndexError::CorruptLayout("trailing bytes before chunk table"));
        }

        let bucket_str = core::str::from_utf8(bucket_bytes).map_err(|_| IndexError::InvalidUtf8("buckets"))?;
        let dir_path_str = core::str::from_utf8(dir_path_bytes).map_err(|_| IndexError::InvalidUtf8("dir_paths"))?;
        let file_path_str = core::str::from_utf8(file_path_bytes).map_err(|_| IndexError::InvalidUtf8("file_paths"))?;

        let view = Self {
            header: IndexHeader {
                version,
                config: IndexConfig::from_parts(config_flags, max_depth, max_file_size),
                built_at_secs,
                root_hash,
                bucket_count,
                dir_count,
                file_count,
                trigram_count,
                always_scan_count,
                total_doc_len_sum,
                total_files_indexed,
            },
            raw_payload,
            chunk_table: info.chunk_table,
            chunk_count: info.chunk_count,
            postings_file_offset,
            meta_verified_chunks: info.meta_chunks.max(preverified_prefix_chunks).min(info.chunk_count),
            fully_verified: fully_verified || info.meta_chunks.max(preverified_prefix_chunks) == info.chunk_count,
            bucket_entries,
            bucket_str,
            dir_entries,
            dir_path_str,
            file_entries,
            file_path_str,
            always_scan_bytes,
            trigram_table,
            postings_bytes,
        };
        view.validate_metadata()?;
        Ok(view)
    }

    fn validate_metadata(&self) -> Result<(), IndexError> {
        let mut end = 0usize;
        for rec in self.bucket_entries.chunks_exact(BUCKET_ENTRY_LEN) {
            if read_u32_le(rec, 0)? as usize != end {
                return Err(IndexError::CorruptLayout("bucket offset"));
            }
            let len = read_u32_le(rec, 4)? as usize;
            if len > usize::from(u16::MAX) {
                return Err(IndexError::CorruptLayout("oversized project bucket"));
            }
            end = end.checked_add(len)
                .ok_or(IndexError::CorruptLayout("bucket length"))?;
            if !self.bucket_str.is_char_boundary(end) {
                return Err(IndexError::CorruptLayout("bucket boundary"));
            }
        }
        if end != self.bucket_str.len() {
            return Err(IndexError::CorruptLayout("bucket arena length"));
        }

        let mut always = self.always_scan_ids();
        let mut indexed = 0u64;
        let mut doc_sum = 0u64;
        // Results may copy a bucket once per entry. A single large bucket
        // referenced by many short paths must not amplify a small index.
        let mut bucket_budget = self.postings_file_offset;
        for (entries, width, paths) in [
            (self.dir_entries, DIR_ENTRY_LEN, self.dir_path_str),
            (self.file_entries, FILE_ENTRY_LEN, self.file_path_str),
        ] {
            let mut offset = 0usize;
            let mut previous = None;
            for (id, rec) in entries.chunks_exact(width).enumerate() {
                let bucket_id = read_u32_le(rec, 8)?;
                if read_u32_le(rec, 0)? as usize != offset || bucket_id >= self.header.bucket_count {
                    return Err(IndexError::CorruptLayout("path offset or bucket id"));
                }
                bucket_budget = bucket_budget.checked_sub(self.bucket(bucket_id).len())
                    .ok_or(IndexError::CorruptLayout("expanded project buckets exceed metadata size"))?;
                let len_depth = read_u32_le(rec, 4)?;
                let len = (len_depth & 0xffff) as usize;
                let next = offset.checked_add(len).ok_or(IndexError::CorruptLayout("path length"))?;
                let path = paths.get(offset..next).ok_or(IndexError::CorruptLayout("path boundary"))?;
                validate_relative_path(path, (len_depth >> 16) as u16)?;
                if previous.is_some_and(|p: &str| p >= path) {
                    return Err(IndexError::CorruptLayout("path order"));
                }
                previous = Some(path);
                offset = next;

                let flags = read_u32_le(rec, 12)?;
                if width == DIR_ENTRY_LEN {
                    if flags & !DIR_FLAG_PROJECT_ROOT != 0 {
                        return Err(IndexError::CorruptLayout("directory flags"));
                    }
                } else {
                    if FileClass::from_u8(flags as u8).is_none()
                        || flags >> 8 & !u32::from(FILE_FLAG_ALWAYS_SCAN | FILE_FLAG_CONTENT_INDEXED) != 0
                    {
                        return Err(IndexError::CorruptLayout("file class or flags"));
                    }
                    let flags = (flags >> 8) as u8;
                    if flags & FILE_FLAG_CONTENT_INDEXED != 0 {
                        indexed += 1;
                        doc_sum += u64::from(read_u32_le(rec, 16)?);
                    }
                    if flags & FILE_FLAG_ALWAYS_SCAN != 0
                        && (flags & FILE_FLAG_CONTENT_INDEXED == 0 || always.next().map(|v| v as usize) != Some(id))
                    {
                        return Err(IndexError::CorruptLayout("always_scan id"));
                    }
                }
            }
            if offset != paths.len() {
                return Err(IndexError::CorruptLayout("path arena length"));
            }
        }
        if always.next().is_some() || indexed != self.header.total_files_indexed || doc_sum != self.header.total_doc_len_sum {
            return Err(IndexError::CorruptLayout("file totals"));
        }

        let eligible = indexed - u64::from(self.header.always_scan_count);
        let mut previous = None;
        let mut offset = 0usize;
        for rec in self.trigram_table.chunks_exact(TRIGRAM_ENTRY_LEN) {
            let key = read_u32_le(rec, 0)?;
            let df = read_u32_le(rec, 4)?;
            let start = usize::try_from(read_u64_le(rec, 8)?)
                .map_err(|_| IndexError::CorruptLayout("posting offset"))?;
            let len = read_u32_le(rec, 16)? as usize;
            if packed_to_dense(key).map(dense_to_packed) != Some(key) || previous.is_some_and(|p| p >= key) {
                return Err(IndexError::CorruptLayout("trigram key or order"));
            }
            previous = Some(key);
            if df == 0 || u64::from(df) > eligible || df as usize > len
                || len > (df as usize).saturating_mul(5) || start != offset
            {
                return Err(IndexError::CorruptLayout("posting count or offset"));
            }
            offset = start.checked_add(len).ok_or(IndexError::CorruptLayout("posting length"))?;
            let encoded = self.postings_bytes.get(start..offset).ok_or(IndexError::CorruptLayout("posting span"))?;
            if self.fully_verified {
                self.validate_postings(encoded, df)?;
            }
        }
        if offset != self.postings_bytes.len() {
            return Err(IndexError::CorruptLayout("posting arena length"));
        }
        Ok(())
    }

    fn validate_postings(&self, encoded: &'buf [u8], df: u32) -> Result<(), IndexError> {
        let mut iter = Self::decode_postings(encoded, df);
        for id in iter.by_ref() {
            let flags = (id as usize).checked_mul(FILE_ENTRY_LEN)
                .and_then(|base| self.file_entries.get(base..))
                .and_then(|row| row.get(13));
            if flags != Some(&FILE_FLAG_CONTENT_INDEXED) {
                return Err(IndexError::CorruptLayout("posting file id"));
            }
        }
        if iter.remaining != 0 || iter.pos != encoded.len() {
            return Err(IndexError::CorruptLayout("invalid posting encoding"));
        }
        Ok(())
    }

    /// Total number of 1-MiB Merkle chunks covering this index's payload.
    #[inline(always)]
    pub const fn chunk_count(&self) -> usize {
        self.chunk_count
    }

    /// Number of leading 1-MiB metadata chunks verified eagerly on open.
    #[inline(always)]
    pub const fn meta_verified_chunks(&self) -> usize {
        self.meta_verified_chunks
    }

    /// True if every 1-MiB chunk (including all posting chunks) has been verified.
    #[inline(always)]
    pub const fn is_fully_verified(&self) -> bool {
        self.fully_verified
    }

    /// Cryptographically verifies a single 1-MiB chunk `chunk_idx` against the verified Merkle
    /// `chunk_table` entry. Returns `Err(IndexError::ChecksumMismatch)` on any altered byte!
    #[inline]
    pub fn verify_chunk(&self, chunk_idx: usize) -> Result<(), IndexError> {
        if chunk_idx >= self.chunk_count {
            return Err(IndexError::CorruptLayout("chunk_idx out of range"));
        }
        verify_chunk_raw(self.raw_payload, self.chunk_table, chunk_idx)
    }

    /// Verifies EVERY 1-MiB chunk in the index (used by `--verify-full`, incremental refresh, and tests).
    pub fn verify_all_chunks(&self) -> Result<(), IndexError> {
        if self.fully_verified {
            return Ok(());
        }
        for c in self.meta_verified_chunks..self.chunk_count {
            self.verify_chunk(c)?;
        }
        for i in 0..self.trigram_count() {
            let (_, df, encoded) = self.raw_trigram_entry(i).ok_or(IndexError::CorruptLayout("trigram span"))?;
            self.validate_postings(encoded, df)?;
        }
        Ok(())
    }

    /// Verifies ONLY the specific 1-MiB chunks overlapping `postings_bytes[posting_off..posting_off+posting_len]`,
    /// recording verified chunk indices in `verified_bitset` so each touched chunk is hashed AT MOST ONCE
    /// (rule 74: verify-once). Returns how many new chunks were hashed during this call.
    pub fn verify_posting_range(
        &self,
        posting_off: usize,
        posting_len: usize,
        verified_bitset: &mut [u64],
    ) -> Result<usize, IndexError> {
        let abs_start = self
            .postings_file_offset
            .checked_add(posting_off)
            .ok_or(IndexError::CorruptLayout("posting_off overflow"))?;
        let abs_end = abs_start
            .checked_add(posting_len)
            .ok_or(IndexError::CorruptLayout("posting_end overflow"))?;
        if abs_end > self.raw_payload.len() {
            return Err(IndexError::CorruptLayout("posting slice out of bounds"));
        }
        if self.fully_verified || posting_len == 0 {
            return Ok(0);
        }
        let first_chunk = abs_start / CHECKSUM_CHUNK_SIZE;
        let last_chunk = (abs_end - 1) / CHECKSUM_CHUNK_SIZE;
        let mut newly_verified = 0usize;
        for c in first_chunk..=last_chunk {
            if c < self.meta_verified_chunks {
                continue;
            }
            let word = c >> 6;
            let mask = 1u64 << (c & 63);
            if let Some(slot) = verified_bitset.get(word) {
                if (*slot & mask) != 0 {
                    continue;
                }
            }
            self.verify_chunk(c)?;
            if let Some(slot) = verified_bitset.get_mut(word) {
                *slot |= mask;
            }
            newly_verified += 1;
        }
        Ok(newly_verified)
    }

    #[inline(always)]
    pub const fn header(&self) -> IndexHeader {
        self.header
    }

    #[inline(always)]
    pub const fn dir_count(&self) -> usize {
        self.header.dir_count as usize
    }

    #[inline(always)]
    pub const fn file_count(&self) -> usize {
        self.header.file_count as usize
    }

    #[inline(always)]
    pub const fn trigram_count(&self) -> usize {
        self.header.trigram_count as usize
    }

    #[inline(always)]
    pub const fn always_scan_count(&self) -> usize {
        self.header.always_scan_count as usize
    }

    /// Resolves a deduplicated project bucket string by ID.
    #[inline]
    pub fn bucket(&self, bucket_id: u32) -> &'buf str {
        let Some(rec) = self.bucket_entries.chunks_exact(BUCKET_ENTRY_LEN).nth(bucket_id as usize) else {
            return "";
        };
        let (Ok(off), Ok(len)) = (read_u32_le(rec, 0), read_u32_le(rec, 4)) else {
            return "";
        };
        self.bucket_str.get(off as usize..).and_then(|tail| tail.get(..len as usize)).unwrap_or("")
    }

    /// Returns the `idx`-th directory record (`0..dir_count()`).
    #[inline]
    pub fn dir(&self, idx: usize) -> Option<DirRecord<'buf>> {
        let base = idx.checked_mul(DIR_ENTRY_LEN)?;
        let rec = self.dir_entries.get(base..)?.first_chunk::<DIR_ENTRY_LEN>()?;
        let path_off = u32::from_le_bytes([rec[0], rec[1], rec[2], rec[3]]) as usize;
        let path_len = u16::from_le_bytes([rec[4], rec[5]]) as usize;
        let depth = u16::from_le_bytes([rec[6], rec[7]]);
        let bucket_id = u32::from_le_bytes([rec[8], rec[9], rec[10], rec[11]]);
        let flags = u32::from_le_bytes([rec[12], rec[13], rec[14], rec[15]]);
        let dir_mtime_secs = u64::from_le_bytes([
            rec[16], rec[17], rec[18], rec[19], rec[20], rec[21], rec[22], rec[23],
        ]);
        let rel_path = self.dir_path_str.get(path_off..path_off.checked_add(path_len)?)?;
        Some(DirRecord {
            rel_path,
            project_bucket: self.bucket(bucket_id),
            depth,
            is_project_root: (flags & DIR_FLAG_PROJECT_ROOT) != 0,
            dir_mtime_secs,
        })
    }

    /// Ultra-lean file path + depth view (reads ONLY 8 bytes; zero bucket/size/mtime decoding!).
    #[inline]
    pub fn file_rel_path_and_depth(&self, file_id: u32) -> Option<(&'buf str, u16)> {
        let base = (file_id as usize).checked_mul(FILE_ENTRY_LEN)?;
        let rec = self.file_entries.get(base..)?.first_chunk::<8>()?;
        let path_off = u32::from_le_bytes([rec[0], rec[1], rec[2], rec[3]]) as usize;
        let path_len = u16::from_le_bytes([rec[4], rec[5]]) as usize;
        let depth = u16::from_le_bytes([rec[6], rec[7]]);
        let rel_path = self.file_path_str.get(path_off..path_off.checked_add(path_len)?)?;
        Some((rel_path, depth))
    }

    /// Ultra-lean depth + file_class view for fast trigram candidate prioritization (reads 3 bytes!).
    #[inline]
    pub fn file_depth_and_class(&self, file_id: u32) -> (u16, FileClass) {
        let base = (file_id as usize).saturating_mul(FILE_ENTRY_LEN);
        match self.file_entries.get(base..).and_then(|tail| tail.first_chunk::<13>()) {
            Some(rec) => (
                u16::from_le_bytes([rec[6], rec[7]]),
                FileClass::from_u8(rec[12]).unwrap_or(FileClass::OtherText),
            ),
            None => (u16::MAX, FileClass::OtherText),
        }
    }

    /// Returns the `file_id`-th file record (`0..file_count()`).
    #[inline]
    pub fn file(&self, file_id: u32) -> Option<FileRecord<'buf>> {
        let base = (file_id as usize).checked_mul(FILE_ENTRY_LEN)?;
        let rec = self.file_entries.get(base..)?.first_chunk::<FILE_ENTRY_LEN>()?;
        let path_off = u32::from_le_bytes([rec[0], rec[1], rec[2], rec[3]]) as usize;
        let path_len = u16::from_le_bytes([rec[4], rec[5]]) as usize;
        let depth = u16::from_le_bytes([rec[6], rec[7]]);
        let bucket_id = u32::from_le_bytes([rec[8], rec[9], rec[10], rec[11]]);
        let file_class = FileClass::from_u8(rec[12])?;
        let flags = rec[13];
        let doc_len_approx = u32::from_le_bytes([rec[16], rec[17], rec[18], rec[19]]);
        let size = u64::from_le_bytes([
            rec[20], rec[21], rec[22], rec[23], rec[24], rec[25], rec[26], rec[27],
        ]);
        let mtime_secs = u64::from_le_bytes([
            rec[28], rec[29], rec[30], rec[31], rec[32], rec[33], rec[34], rec[35],
        ]);
        let rel_path = self.file_path_str.get(path_off..path_off.checked_add(path_len)?)?;
        Some(FileRecord {
            file_id,
            rel_path,
            project_bucket: self.bucket(bucket_id),
            depth,
            size,
            mtime_secs,
            file_class,
            doc_len_approx,
            always_scan: (flags & FILE_FLAG_ALWAYS_SCAN) != 0,
            content_indexed: (flags & FILE_FLAG_CONTENT_INDEXED) != 0,
        })
    }

    /// Iterates all indexed directories in deterministic sorted order.
    pub fn dirs(&self) -> impl Iterator<Item = DirRecord<'buf>> + '_ {
        (0..self.dir_count()).filter_map(move |i| self.dir(i))
    }

    /// Iterates all indexed files in deterministic sorted order (`file_id = 0..file_count()`).
    pub fn files(&self) -> impl Iterator<Item = FileRecord<'buf>> + '_ {
        (0..self.header.file_count).filter_map(move |id| self.file(id))
    }

    /// Binary-searches the sorted file table for an exact relative path.
    pub fn find_file_by_path(&self, rel_path: &str) -> Option<FileRecord<'buf>> {
        let mut lo = 0u32;
        let mut hi = self.header.file_count;
        let target = rel_path.as_bytes();
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let rec = self.file(mid)?;
            match rec.rel_path.as_bytes().cmp(target) {
                core::cmp::Ordering::Less => lo = mid + 1,
                core::cmp::Ordering::Greater => hi = mid,
                core::cmp::Ordering::Equal => return Some(rec),
            }
        }
        None
    }

    /// Iterates sorted `file_id`s marked as `always_scan` (trigram overflow files).
    pub fn always_scan_ids(&self) -> impl Iterator<Item = u32> + '_ {
        self.always_scan_bytes
            .chunks_exact(ALWAYS_SCAN_ENTRY_LEN)
            .filter_map(|c| c.first_chunk::<4>().copied().map(u32::from_le_bytes))
    }

    /// Returns the `idx`-th trigram table entry `(packed_trigram, df, encoded_postings)`.
    #[inline]
    pub fn trigram_entry(&self, idx: usize) -> Option<(u32, u32, &'buf [u8])> {
        let entry = self.raw_trigram_entry(idx)?;
        if self.fully_verified {
            return Some(entry);
        }
        let (df, encoded) = self.lookup_trigram(entry.0)?;
        Some((entry.0, df, encoded))
    }

    // Internal callers may access bytes directly after verify_all_chunks().
    fn raw_trigram_entry(&self, idx: usize) -> Option<(u32, u32, &'buf [u8])> {
        let base = idx.checked_mul(TRIGRAM_ENTRY_LEN)?;
        let rec = self.trigram_table.get(base..)?.first_chunk::<TRIGRAM_ENTRY_LEN>()?;
        let trigram = u32::from_le_bytes([rec[0], rec[1], rec[2], rec[3]]);
        let df = u32::from_le_bytes([rec[4], rec[5], rec[6], rec[7]]);
        let off = u64::from_le_bytes([
            rec[8], rec[9], rec[10], rec[11], rec[12], rec[13], rec[14], rec[15],
        ]);
        let len = u32::from_le_bytes([rec[16], rec[17], rec[18], rec[19]]) as usize;
        let Ok(off_usize) = usize::try_from(off) else { return None };
        let slice = self.postings_bytes.get(off_usize..off_usize.checked_add(len)?)?;
        Some((trigram, df, slice))
    }

    /// O(log T) binary search for a packed `u32` trigram key; returns `(df, encoded_postings)`.
    pub fn lookup_trigram(&self, packed_trigram: u32) -> Option<(u32, &'buf [u8])> {
        match self.lookup_trigram_verified(packed_trigram, &mut []) {
            Ok((found, _)) => found,
            Err(_) => None,
        }
    }

    /// O(log T) binary search for `packed_trigram` that cryptographically verifies EVERY 1-MiB
    /// Merkle chunk overlapping the returned posting slice BEFORE returning it!
    /// Returns `(Some((df, slice)), newly_verified_chunks)` or `Err(IndexError::ChecksumMismatch)`.
    pub fn lookup_trigram_verified(
        &self,
        packed_trigram: u32,
        verified_bitset: &mut [u64],
    ) -> Result<(Option<(u32, &'buf [u8])>, usize), IndexError> {
        let Some((df, offset, len)) = self.lookup_trigram_posting_span(packed_trigram)? else {
            return Ok((None, 0));
        };
        let newly = self.verify_posting_range(offset, len, verified_bitset)?;
        let slice = self.postings_bytes.get(offset..).and_then(|tail| tail.get(..len))
            .ok_or(IndexError::CorruptLayout("posting slice out of bounds"))?;
        if !self.fully_verified {
            self.validate_postings(slice, df)?;
        }
        Ok((Some((df, slice)), newly))
    }

    /// Iterates decoded `u32` file IDs from a delta-varint posting slice.
    #[inline]
    pub fn decode_postings(encoded: &'buf [u8], expected_count: u32) -> PostingIter<'buf> {
        PostingIter {
            bytes: encoded,
            pos: 0,
            prev: 0,
            first: true,
            remaining: expected_count,
        }
    }
}

/// Streaming zero-allocation decoder for delta-varint-encoded sorted `u32` file IDs.
#[derive(Clone, Copy, Debug)]
pub struct PostingIter<'buf> {
    bytes: &'buf [u8],
    pos: usize,
    prev: u32,
    first: bool,
    remaining: u32,
}

impl<'buf> Iterator for PostingIter<'buf> {
    type Item = u32;

    #[inline]
    fn next(&mut self) -> Option<u32> {
        if self.remaining == 0 || self.pos >= self.bytes.len() {
            return None;
        }
        // Leave the cursor exhausted on any malformed delta. A nonzero
        // remaining count distinguishes failure from a complete list.
        let mut pos = self.pos;
        self.pos = self.bytes.len();
        let mut val = 0u32;
        for shift in [0, 7, 14, 21, 28] {
            let b = *self.bytes.get(pos)?;
            pos += 1;
            if shift == 28 && b > 0x0f {
                return None;
            }
            val |= u32::from(b & 0x7f) << shift;
            if b < 0x80 {
                if shift > 0 && b == 0 {
                    return None;
                }
                break;
            }
        }
        let id = if self.first {
            self.first = false;
            val
        } else {
            self.prev.checked_add(val)?.checked_add(1)?
        };
        self.pos = pos;
        self.prev = id;
        self.remaining -= 1;
        Some(id)
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let r = self.remaining as usize;
        (0, Some(r.min(self.bytes.len() - self.pos)))
    }
}

// ============================================================================
// Trigram Candidate Query Engine
// ============================================================================

/// Result of querying the inverted trigram index for content-scan candidates.
#[derive(Debug)]
pub struct CandidatePlan<'a> {
    /// Sorted unique `file_id`s to `pread` + SIMD-scan.
    pub file_ids: OwnVec<u32, SharedAlloc<'a>>,
    /// True if at least one significant query term had no indexable trigrams (< 3 chars or
    /// non-alphabet) and required scanning all content-indexed files.
    pub full_scan_required: bool,
    /// True if `max_candidates` trimmed lower-priority single-clause matches.
    pub truncated_by_budget: bool,
    /// Upper-bound document frequency per query term computed from trigram posting lists.
    pub term_df_upper: [u64; MAX_TERMS],
    /// Number of 1-MiB posting chunks cryptographically verified on demand during this query.
    pub chunks_verified_on_demand: usize,
}

enum ClauseSet<'a> {
    /// Exact sorted unique `file_id` list for this clause.
    List(OwnVec<u32, SharedAlloc<'a>>),
    /// Clause contains an unprunable term (< 3 chars / non-alphabet); matches all indexed files.
    AllIndexed,
}

/// Collects the sorted, deduplicated 1-MiB chunk indices (`>= meta_verified_chunks`) overlapping
/// the posting slices of all trigrams needed by `query`, reading ONLY the already-verified
/// `trigram_table` (zero unverified posting bytes touched!).
///
/// Parallel drivers can hash these few chunks (~4-10 chunks = 4-10 MiB) across worker threads
/// concurrently and pass the resulting verified bitset to [`query_candidates_with_verified`].
pub fn collect_query_posting_chunks<'a>(
    view: &IndexView<'_>,
    query: &Query<'_>,
    alloc: SharedAlloc<'a>,
) -> OwnVec<usize, SharedAlloc<'a>> {
    let mut chunks = OwnVec::new_in(alloc);
    if view.fully_verified || query.terms.is_empty() || view.file_count() == 0 {
        return chunks;
    }
    let term_count = query.terms.len().min(MAX_TERMS);
    for term in query.terms.iter().take(term_count) {
        let trigrams = extract_query_term_trigrams(term, query.case_sensitive, alloc);
        for &tri in trigrams.iter() {
            // This is only a prefetch hint. If incomplete, leave verification to
            // lookup_trigram_verified, which can report the underlying error.
            let (off, len) = match view.lookup_trigram_posting_span(tri) {
                Ok(Some((_, off, len))) => (off, len),
                Ok(None) => continue,
                Err(_) => return OwnVec::new_in(alloc),
            };
            let Some(start) = view.postings_file_offset.checked_add(off) else {
                return OwnVec::new_in(alloc);
            };
            let Some(end) = start.checked_add(len) else {
                return OwnVec::new_in(alloc);
            };
            if end > view.raw_payload.len() {
                return OwnVec::new_in(alloc);
            }
            if len > 0 {
                let first = (start / CHECKSUM_CHUNK_SIZE).max(view.meta_verified_chunks);
                for chunk in first..end.div_ceil(CHECKSUM_CHUNK_SIZE) {
                    if chunks.try_push(chunk).is_err() {
                        return OwnVec::new_in(alloc);
                    }
                }
            }
        }
    }
    chunks.as_mut_slice().sort_unstable();
    chunks.dedup_by(|a, b| a == b);
    chunks
}

impl<'buf> IndexView<'buf> {
    /// Returns (df, offset, length) using only verified metadata.
    fn lookup_trigram_posting_span(&self, packed_trigram: u32) -> Result<Option<(u32, usize, usize)>, IndexError> {
        let mut lo = 0usize;
        let mut hi = self.trigram_count();
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let base = mid.checked_mul(TRIGRAM_ENTRY_LEN)
                .ok_or(IndexError::CorruptLayout("trigram entry offset"))?;
            let rec = self.trigram_table.get(base..)
                .and_then(|tail| tail.get(..TRIGRAM_ENTRY_LEN))
                .ok_or(IndexError::CorruptLayout("trigram_table out of bounds"))?;
            match read_u32_le(rec, 0)?.cmp(&packed_trigram) {
                core::cmp::Ordering::Less => lo = mid + 1,
                core::cmp::Ordering::Greater => hi = mid,
                core::cmp::Ordering::Equal => {
                    let df = read_u32_le(rec, 4)?;
                    let offset = usize::try_from(read_u64_le(rec, 8)?)
                        .map_err(|_| IndexError::CorruptLayout("posting_off overflow"))?;
                    let len = usize::try_from(read_u32_le(rec, 16)?)
                        .map_err(|_| IndexError::CorruptLayout("posting_len overflow"))?;
                    return Ok(Some((df, offset, len)));
                }
            }
        }
        Ok(None)
    }
}

/// Computes content-scan candidate `file_id`s from `view` for `query`.
///
/// Every touched posting slice's 1-MiB Merkle chunk(s) are cryptographically verified on demand
/// via [`IndexView::lookup_trigram_verified`] BEFORE decoding (returns `Err(IndexError::ChecksumMismatch)`
/// on any altered byte!).
pub fn query_candidates<'a>(
    view: &IndexView<'_>,
    query: &Query<'_>,
    max_candidates: usize,
    priority_file_ids: &[u32],
    alloc: SharedAlloc<'a>,
) -> Result<CandidatePlan<'a>, IndexError> {
    let words = view.chunk_count().div_ceil(64).max(1);
    let mut verified_bitset = OwnVec::try_with_capacity_in(words, alloc).map_err(|_| IndexError::AllocFailed)?;
    verified_bitset.resize(words, 0u64);
    query_candidates_with_verified(
        view,
        query,
        max_candidates,
        priority_file_ids,
        verified_bitset.as_mut_slice(),
        alloc,
    )
}

/// Same as [`query_candidates`], accepting a caller-supplied `verified_bitset` of already-verified
/// posting chunks (e.g. hashed in parallel across threads after [`collect_query_posting_chunks`]).
pub fn query_candidates_with_verified<'a>(
    view: &IndexView<'_>,
    query: &Query<'_>,
    max_candidates: usize,
    priority_file_ids: &[u32],
    verified_bitset: &mut [u64],
    alloc: SharedAlloc<'a>,
) -> Result<CandidatePlan<'a>, IndexError> {
    let mut term_df_upper = [0u64; MAX_TERMS];
    let mut chunks_verified_on_demand = 0usize;
    if query.terms.is_empty() || view.file_count() == 0 {
        return Ok(CandidatePlan {
            file_ids: OwnVec::new_in(alloc),
            full_scan_required: false,
            truncated_by_budget: false,
            term_df_upper,
            chunks_verified_on_demand,
        });
    }

    let clause_count = usize::from(query.clause_count).clamp(1, MAX_TERMS);
    let has_significant = query.terms.iter().any(|t| !t.is_stopword);

    // Track per-clause significance and accumulated sorted candidate IDs.
    let mut clause_sets = OwnVec::try_with_capacity_in(clause_count, alloc).map_err(|_| IndexError::AllocFailed)?;
    clause_sets.resize_with(clause_count, || (false, ClauseSet::List(OwnVec::new_in(alloc))));

    let mut scratch_union: OwnVec<u32, SharedAlloc<'a>> = OwnVec::new_in(alloc);

    for (term, term_df) in query.terms.iter().zip(term_df_upper.iter_mut()) {
        let cid = usize::from(term.clause_id).min(clause_count - 1);
        let (significant, clause) = clause_sets.as_mut_slice().get_mut(cid)
            .ok_or(IndexError::CorruptLayout("missing candidate clause"))?;
        *significant |= !term.is_stopword;

        let trigrams = extract_query_term_trigrams(term, query.case_sensitive, alloc);
        if trigrams.is_empty() {
            *term_df = view.header.total_files_indexed;
            // Short stopwords (`"an"`, `"of"`, `"to"`) must not force a 500k full scan when
            // significant terms exist (and `max_candidates < usize::MAX`).
            if !term.is_stopword || !has_significant || max_candidates == usize::MAX {
                *clause = ClauseSet::AllIndexed;
            }
            continue;
        }

        // Recall-safe fuzzy prefilter (`term~d`): each edit can disrupt at most 3 trigrams of an
        // ASCII query term. If `trigrams.len() <= 3 * d` (or non-ASCII), 0 query trigrams are
        // guaranteed to survive so we scan all indexed files; otherwise at least one query trigram
        // MUST appear in any match, so the UNION of all present query-trigram posting lists is
        // 100% recall-safe without false negatives!
        let fuzzy = term.fuzzy_max_dist > 0;
        if fuzzy {
            let max_disrupted = usize::from(term.fuzzy_max_dist) * 3;
            if term.is_non_ascii || trigrams.len() <= max_disrupted {
                *term_df = view.header.total_files_indexed;
                *clause = ClauseSet::AllIndexed;
                continue;
            }
        }

        let mut postings: OwnVec<(u32, &[u8]), SharedAlloc<'a>> = OwnVec::new_in(alloc);
        for &tri in trigrams.iter() {
            let (found, newly) = view.lookup_trigram_verified(tri, verified_bitset)?;
            chunks_verified_on_demand = chunks_verified_on_demand.checked_add(newly)
                .ok_or(IndexError::CorruptLayout("verified chunk count overflow"))?;
            match found {
                Some((df, slice)) if df > 0 => {
                    postings.try_push((df, slice)).map_err(|_| IndexError::AllocFailed)?;
                }
                Some(_) | None => {
                    if !fuzzy {
                        postings.clear();
                        break;
                    }
                }
            }
        }

        // Intersect rarest first for exact matches. Fuzzy matches need a union.
        if !fuzzy {
            postings.as_mut_slice().sort_unstable_by_key(|&(df, _)| df);
        }
        let Some((&(first_df, first_slice), rest)) = postings.as_slice().split_first() else {
            continue;
        };
        let count = usize::try_from(first_df).map_err(|_| IndexError::CorruptLayout("posting count"))?;
        let mut acc = OwnVec::try_with_capacity_in(count, alloc).map_err(|_| IndexError::AllocFailed)?;
        for id in IndexView::decode_postings(first_slice, first_df) {
            acc.try_push(id).map_err(|_| IndexError::AllocFailed)?;
        }
        for &(df, slice) in rest {
            let ids = IndexView::decode_postings(slice, df);
            if fuzzy {
                union_sorted_into(acc.as_slice(), ids, &mut scratch_union)?;
                core::mem::swap(&mut acc, &mut scratch_union);
            } else if acc.is_empty() {
                break;
            } else {
                intersect_sorted_in_place(&mut acc, ids);
            }
        }

        *term_df = u64::try_from(acc.len()).map_err(|_| IndexError::CorruptLayout("candidate count"))?;
        if acc.is_empty() {
            continue;
        }
        if let ClauseSet::List(existing) = clause {
            if existing.is_empty() {
                *existing = acc;
            } else {
                union_sorted_into(existing.as_slice(), acc.iter().copied(), &mut scratch_union)?;
                core::mem::swap(existing, &mut scratch_union);
            }
        }
    }

    // Check if any active clause requires scanning all indexed files.
    let any_all_indexed = clause_sets.iter().any(|(sig, set)| {
        matches!(set, ClauseSet::AllIndexed) && (*sig || !has_significant || max_candidates == usize::MAX)
    });

    if any_all_indexed {
        let mut all_ids = OwnVec::new_in(alloc);
        let cap = usize::try_from(view.header.total_files_indexed)
            .map_err(|_| IndexError::CorruptLayout("total_files_indexed"))?
            .saturating_add(view.always_scan_count())
            .min(view.file_count());
        all_ids.try_reserve(cap).map_err(|_| IndexError::AllocFailed)?;
        for rec in view.files() {
            if rec.content_indexed || rec.always_scan {
                all_ids.try_push(rec.file_id).map_err(|_| IndexError::AllocFailed)?;
            }
        }
        if all_ids.len() <= max_candidates {
            return Ok(CandidatePlan {
                file_ids: all_ids,
                full_scan_required: true,
                truncated_by_budget: false,
                term_df_upper,
                chunks_verified_on_demand,
            });
        }
        let trimmed = trim_all_indexed_by_priority(view, &all_ids, max_candidates, priority_file_ids, alloc)?;
        return Ok(CandidatePlan {
            file_ids: trimmed,
            full_scan_required: true,
            truncated_by_budget: true,
            term_df_upper,
            chunks_verified_on_demand,
        });
    }

    // Collect non-empty clause slices + always_scan slice for a single linear k-way merge!
    struct MergeStream<'s> {
        ids: &'s [u32],
        pos: usize,
        is_sig: bool,
        is_always: bool,
        clause_df: u32,
    }

    // The streams borrow this storage and must be dropped first.
    let mut always_vec = OwnVec::new_in(alloc);
    let mut streams: OwnVec<MergeStream<'_>, SharedAlloc<'a>> = OwnVec::new_in(alloc);
    let mut upper_bound_total = 0usize;
    let mut sig_stream_count = 0u64;

    for (sig, set) in clause_sets.iter() {
        if let ClauseSet::List(list) = set {
            if !list.is_empty() {
                let is_sig = *sig || !has_significant;
                // Skip pure stopword-only clauses when budget-capped and significant clauses exist,
                // EXCEPT when a quoted phrase is active (e.g. `"this is cool"`) so finite phrase
                // stopword posting lists (`this`) still prioritize multi-term phrase candidates!
                if !is_sig && has_significant && max_candidates < usize::MAX && query.phrases.is_empty() {
                    continue;
                }
                if is_sig {
                    sig_stream_count += 1;
                }
                upper_bound_total = upper_bound_total.saturating_add(list.len());
                streams.try_push(MergeStream {
                    ids: list.as_slice(),
                    pos: 0,
                    is_sig,
                    is_always: false,
                    clause_df: u32::try_from(list.len()).map_err(|_| IndexError::CorruptLayout("clause file count"))?,
                }).map_err(|_| IndexError::AllocFailed)?;
            }
        }
    }

    let include_always_stream =
        view.always_scan_count() > 0 && (max_candidates == usize::MAX || upper_bound_total < max_candidates);
    if include_always_stream {
        always_vec.try_reserve(view.always_scan_count()).map_err(|_| IndexError::AllocFailed)?;
        for id in view.always_scan_ids() {
            always_vec.try_push(id).map_err(|_| IndexError::AllocFailed)?;
        }
        upper_bound_total = upper_bound_total.saturating_add(always_vec.len());
        streams.try_push(MergeStream {
            ids: always_vec.as_slice(),
            pos: 0,
            is_sig: false,
            is_always: true,
            clause_df: u32::MAX,
        }).map_err(|_| IndexError::AllocFailed)?;
    }

    if streams.is_empty() {
        return Ok(CandidatePlan {
            file_ids: OwnVec::new_in(alloc),
            full_scan_required: false,
            truncated_by_budget: false,
            term_df_upper,
            chunks_verified_on_demand,
        });
    }

    // Fast path: if total postings across all streams <= max_candidates, simple sorted dedup merge!
    if upper_bound_total <= max_candidates {
        let mut merged = OwnVec::new_in(alloc);
        merged.try_reserve(upper_bound_total.min(view.file_count())).map_err(|_| IndexError::AllocFailed)?;
        loop {
            let mut min_id = u32::MAX;
            for st in streams.iter() {
                if let Some(&id) = st.ids.get(st.pos) {
                    if id < min_id {
                        min_id = id;
                    }
                }
            }
            if min_id == u32::MAX {
                break;
            }
            for st in streams.as_mut_slice().iter_mut() {
                if st.ids.get(st.pos) == Some(&min_id) {
                    st.pos += 1;
                }
            }
            merged.try_push(min_id).map_err(|_| IndexError::AllocFailed)?;
        }
        return Ok(CandidatePlan {
            file_ids: merged,
            full_scan_required: false,
            truncated_by_budget: false,
            term_df_upper,
            chunks_verified_on_demand,
        });
    }

    // Budgeted tiered k-way merge: score every unique candidate by quorum + rarity + priority!
    let mut scored: OwnVec<(u64, u32), SharedAlloc<'a>> = OwnVec::new_in(alloc);
    scored.try_reserve(upper_bound_total.min(view.file_count())).map_err(|_| IndexError::AllocFailed)?;
    let mut prio_pos = 0usize;
    let mut full_quorum_count = 0usize;
    let mut multi_clause_count = 0usize;
    let mut priority_count = 0usize;

    loop {
        let mut min_id = u32::MAX;
        for st in streams.iter() {
            if let Some(&id) = st.ids.get(st.pos) {
                if id < min_id {
                    min_id = id;
                }
            }
        }
        if min_id == u32::MAX {
            break;
        }

        let mut sig_hits = 0u64;
        let mut any_hits = 0u64;
        let mut is_always = false;
        let mut min_df = u32::MAX;

        for st in streams.as_mut_slice().iter_mut() {
            if st.ids.get(st.pos) == Some(&min_id) {
                st.pos += 1;
                if st.is_always {
                    is_always = true;
                } else {
                    any_hits += 1;
                    if st.is_sig {
                        sig_hits += 1;
                        if st.clause_df < min_df {
                            min_df = st.clause_df;
                        }
                    }
                }
            }
        }

        while priority_file_ids.get(prio_pos).is_some_and(|&id| id < min_id) {
            prio_pos += 1;
        }
        let is_priority = priority_file_ids.get(prio_pos) == Some(&min_id);
        if is_priority {
            priority_count += 1;
        }
        if sig_stream_count >= 2 {
            if sig_hits >= sig_stream_count {
                full_quorum_count += 1;
            }
            if sig_hits >= 2 {
                multi_clause_count += 1;
            }
        }

        let (depth, fc) = view.file_depth_and_class(min_id);
        let depth_score = 63u64.saturating_sub(u64::from(depth.min(63)));
        let class_score = u64::from(file_class_priority(fc));

        let inv_df = u64::from(u32::MAX - min_df);
        let key: u64 = (sig_hits.min(255) << 56)
            | (u64::from(is_priority) << 55)
            | (inv_df << 23)
            | (any_hits.min(255) << 15)
            | (depth_score << 9)
            | (class_score << 1)
            | u64::from(is_always);

        scored.try_push((key, min_id)).map_err(|_| IndexError::AllocFailed)?;
    }

    // Smart multi-term candidate capping: when a multi-term query already has strong exact
    // multi-clause / full-quorum hits in the trigram index, cap reads tightly around the top
    // quorum + path-priority hits instead of reading hundreds of noisy single-term files!
    let effective_cap = if max_candidates == usize::MAX || sig_stream_count < 2 {
        max_candidates
    } else if full_quorum_count >= 12 {
        full_quorum_count
            .min(96)
            .saturating_add(priority_count.min(24))
            .saturating_add(16)
            .min(max_candidates)
    } else if multi_clause_count >= 20 {
        multi_clause_count
            .min(112)
            .saturating_add(priority_count.min(24))
            .saturating_add(16)
            .min(max_candidates)
    } else {
        max_candidates
    };

    let truncated = scored.len() > effective_cap;
    if truncated {
        let slice = scored.as_mut_slice();
        let pivot = effective_cap;
        slice.select_nth_unstable_by(pivot, |a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
        scored.truncate(effective_cap);
    }

    let mut file_ids = OwnVec::new_in(alloc);
    file_ids.try_reserve(scored.len()).map_err(|_| IndexError::AllocFailed)?;
    for &(_, id) in scored.iter() {
        file_ids.try_push(id).map_err(|_| IndexError::AllocFailed)?;
    }
    file_ids.as_mut_slice().sort_unstable();

    Ok(CandidatePlan {
        file_ids,
        full_scan_required: false,
        truncated_by_budget: truncated,
        term_df_upper,
        chunks_verified_on_demand,
    })
}

fn trim_all_indexed_by_priority<'a>(
    view: &IndexView<'_>,
    all_ids: &[u32],
    max_candidates: usize,
    priority_file_ids: &[u32],
    alloc: SharedAlloc<'a>,
) -> Result<OwnVec<u32, SharedAlloc<'a>>, IndexError> {
    let mut scored: OwnVec<(u64, u32), SharedAlloc<'a>> = OwnVec::new_in(alloc);
    scored.try_reserve(all_ids.len()).map_err(|_| IndexError::AllocFailed)?;
    let mut prio_pos = 0usize;
    for &id in all_ids {
        while priority_file_ids.get(prio_pos).is_some_and(|&priority| priority < id) {
            prio_pos += 1;
        }
        let is_priority = priority_file_ids.get(prio_pos) == Some(&id);
        let key = match view.file(id) {
            Some(rec) => {
                let d = 63u64.saturating_sub(u64::from(rec.depth.min(63)));
                let c = u64::from(file_class_priority(rec.file_class));
                (u64::from(is_priority) << 63) | (c << 56) | (d << 48) | (rec.mtime_secs & 0xFFFF_FFFF_FFFF)
            }
            None => 0,
        };
        scored.try_push((key, id)).map_err(|_| IndexError::AllocFailed)?;
    }
    if scored.len() > max_candidates {
        scored
            .as_mut_slice()
            .select_nth_unstable_by(max_candidates, |a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
        scored.truncate(max_candidates);
    }
    let mut out = OwnVec::new_in(alloc);
    out.try_reserve(scored.len()).map_err(|_| IndexError::AllocFailed)?;
    for &(_, id) in scored.iter() {
        out.try_push(id).map_err(|_| IndexError::AllocFailed)?;
    }
    out.as_mut_slice().sort_unstable();
    Ok(out)
}

#[inline]
const fn file_class_priority(fc: FileClass) -> u8 {
    match fc {
        FileClass::Code => 5,
        FileClass::Doc => 4,
        FileClass::Config => 3,
        FileClass::OtherText => 2,
        FileClass::LockOrGenerated => 1,
        FileClass::Binary => 0,
    }
}

/// Intersects sorted `acc` in-place with sorted iterator `rhs`.
fn intersect_sorted_in_place<I: Iterator<Item = u32>>(
    acc: &mut OwnVec<u32, SharedAlloc<'_>>,
    mut rhs: I,
) {
    let mut current = rhs.next();
    acc.retain(|&left| {
        while current.is_some_and(|right| right < left) {
            current = rhs.next();
        }
        current == Some(left)
    });
}

/// Computes the union of two strictly increasing streams into `out`.
fn union_sorted_into(
    a: &[u32],
    b: impl Iterator<Item = u32>,
    out: &mut OwnVec<u32, SharedAlloc<'_>>,
) -> Result<(), IndexError> {
    out.clear();
    let capacity = a.len().checked_add(b.size_hint().0).ok_or(IndexError::AllocFailed)?;
    out.try_reserve(capacity).map_err(|_| IndexError::AllocFailed)?;
    let mut lhs = a.iter().copied().peekable();
    for right in b {
        while let Some(left) = lhs.next_if(|&left| left <= right) {
            if left < right {
                out.try_push(left).map_err(|_| IndexError::AllocFailed)?;
            }
        }
        out.try_push(right).map_err(|_| IndexError::AllocFailed)?;
    }
    for left in lhs {
        out.try_push(left).map_err(|_| IndexError::AllocFailed)?;
    }
    Ok(())
}

// ============================================================================
// Index Builder (Cold Build + 2-Pass Exact-Size Direct Delta-Varint Encoder)
// ============================================================================

/// Owned directory input record for [`IndexBuilder`] and [`update_index_incremental`].
#[derive(Debug)]
pub struct DirInput<'a> {
    pub rel_path: OwnString<SharedAlloc<'a>>,
    pub project_bucket: OwnString<SharedAlloc<'a>>,
    pub depth: u16,
    pub is_project_root: bool,
    pub dir_mtime_secs: u64,
}

/// File metadata shared by raw and pre-extracted inputs to [`IndexBuilder`].
pub struct FileInput<'a> {
    pub rel_path: &'a str,
    pub project_bucket: &'a str,
    pub depth: u16,
    pub size: u64,
    pub mtime_secs: u64,
    pub file_class: FileClass,
}

/// Internal pending file record referencing a contiguous slice in `builder.trigram_pool`.
struct PendingFile<'a> {
    rel_path: OwnString<SharedAlloc<'a>>,
    project_bucket: OwnString<SharedAlloc<'a>>,
    depth: u16,
    size: u64,
    mtime_secs: u64,
    file_class: FileClass,
    doc_len_approx: u32,
    always_scan: bool,
    content_indexed: bool,
    tri_start: usize,
    tri_len: usize,
}

impl PendingFile<'_> {
    fn trigrams<'p>(&self, pool: &'p [u16]) -> Result<&'p [u16], IndexError> {
        pool.get(self.tri_start..)
            .and_then(|tail| tail.get(..self.tri_len))
            .ok_or(IndexError::CorruptLayout("file trigram range"))
    }
}

fn validate_file_postings(content_indexed: bool, always_scan: bool, trigrams: &[u16]) -> Result<(), IndexError> {
    if (!content_indexed && always_scan) || ((!content_indexed || always_scan) && !trigrams.is_empty()) {
        return Err(IndexError::CorruptLayout("inconsistent file postings"));
    }
    Ok(())
}

fn index_buffer<'a, T: Copy>(
    value: T,
    len: usize,
    alloc: SharedAlloc<'a>,
) -> Result<OwnVec<T, SharedAlloc<'a>>, IndexError> {
    let mut buf = OwnVec::try_with_capacity_in(len, alloc).map_err(|_| IndexError::AllocFailed)?;
    buf.resize(len, value);
    Ok(buf)
}

/// Builds a deterministic `BFX1` binary index in two linear L2-resident passes (zero intermediate CSR!).
pub struct IndexBuilder<'a> {
    root_hash: [u8; 32],
    config: IndexConfig,
    built_at_secs: u64,
    dirs: OwnVec<DirInput<'a>, SharedAlloc<'a>>,
    files: OwnVec<PendingFile<'a>, SharedAlloc<'a>>,
    trigram_pool: OwnVec<u16, SharedAlloc<'a>>,
    // Infallible add methods defer allocation errors until finish.
    error: Option<IndexError>,
    alloc: SharedAlloc<'a>,
}

impl<'a> IndexBuilder<'a> {
    pub fn new(
        root_hash: [u8; 32],
        config: IndexConfig,
        built_at_secs: u64,
        alloc: SharedAlloc<'a>,
    ) -> Self {
        Self {
            root_hash,
            config,
            built_at_secs,
            dirs: OwnVec::new_in(alloc),
            files: OwnVec::new_in(alloc),
            trigram_pool: OwnVec::new_in(alloc),
            error: None,
            alloc,
        }
    }

    pub fn reserve_hint(&mut self, dirs: usize, files: usize, trigrams: usize) {
        let _ = self.dirs.try_reserve(dirs);
        let _ = self.files.try_reserve(files);
        let _ = self.trigram_pool.try_reserve(trigrams);
    }

    pub fn add_dir(
        &mut self,
        rel_path: &str,
        project_bucket: &str,
        depth: u16,
        is_project_root: bool,
        dir_mtime_secs: u64,
    ) {
        let mut rp = OwnString::new_in(self.alloc);
        let mut pb = OwnString::new_in(self.alloc);
        if rp.try_push_str(rel_path).is_err() || pb.try_push_str(project_bucket).is_err() {
            self.error = Some(IndexError::AllocFailed);
            return;
        }
        if self.dirs.try_push(DirInput {
            rel_path: rp,
            project_bucket: pb,
            depth,
            is_project_root,
            dir_mtime_secs,
        }).is_err() {
            self.error = Some(IndexError::AllocFailed);
        }
    }

    /// Adds a file and extracts trigrams directly from `content` (convenient for tests & single-threaded callers).
    pub fn add_file_with_bytes(
        &mut self,
        file: FileInput<'_>,
        content: Option<&[u8]>,
        extractor: &mut TrigramExtractor,
    ) {
        let tri_start = self.trigram_pool.len();
        let (doc_len_approx, always_scan, content_indexed) = match content {
            Some(bytes) if !bytes.is_empty() && !file.file_class.skip_content_scan() && !is_likely_binary(bytes) => {
                let dl = u32::try_from((bytes.len() / 5).max(1)).unwrap_or(u32::MAX);
                match extractor.extract_into(bytes, &mut self.trigram_pool) {
                    ExtractOutcome::Indexed(_) => (dl, false, true),
                    ExtractOutcome::Overflow => (dl, true, true),
                }
            }
            Some(_) | None => (0, false, false),
        };
        self.push_pending_file(file, doc_len_approx, always_scan, content_indexed, tri_start);
    }

    /// Adds a file whose trigrams were already extracted in parallel by a worker thread.
    pub fn add_file_with_trigrams(
        &mut self,
        file: FileInput<'_>,
        doc_len_approx: u32,
        always_scan: bool,
        content_indexed: bool,
        trigrams: &[u16],
    ) {
        if let Err(error) = validate_file_postings(content_indexed, always_scan, trigrams) {
            self.error = Some(error);
            return;
        }
        let tri_start = self.trigram_pool.len();
        if self.trigram_pool.try_extend_from_slice(trigrams).is_err() {
            self.error = Some(IndexError::AllocFailed);
            return;
        }
        self.push_pending_file(file, doc_len_approx, always_scan, content_indexed, tri_start);
    }

    fn push_pending_file(
        &mut self,
        file: FileInput<'_>,
        doc_len_approx: u32,
        always_scan: bool,
        content_indexed: bool,
        tri_start: usize,
    ) {
        let mut rp = OwnString::new_in(self.alloc);
        let mut pb = OwnString::new_in(self.alloc);
        if rp.try_push_str(file.rel_path).is_err() || pb.try_push_str(file.project_bucket).is_err() {
            self.error = Some(IndexError::AllocFailed);
            return;
        }
        if self.files.try_push(PendingFile {
            rel_path: rp,
            project_bucket: pb,
            depth: file.depth,
            size: file.size,
            mtime_secs: file.mtime_secs,
            file_class: file.file_class,
            doc_len_approx,
            always_scan,
            content_indexed,
            tri_start,
            tri_len: self.trigram_pool.len() - tri_start,
        }).is_err() {
            self.error = Some(IndexError::AllocFailed);
        }
    }

    /// Sorts all tables deterministically and serializes the complete checksummed `BFX1` bytes.
    pub fn finish_to_bytes(mut self) -> Result<(OwnVec<u8, SharedAlloc<'a>>, IndexHeader), IndexError> {
        if let Some(error) = self.error {
            return Err(error);
        }
        let alloc = self.alloc;

        // 1. Sort dirs & files deterministically by `rel_path` bytes (deduplicating accidental duplicates).
        self.dirs
            .as_mut_slice()
            .sort_unstable_by(|a, b| a.rel_path.as_bytes().cmp(b.rel_path.as_bytes()));
        self.dirs
            .dedup_by(|a, b| a.rel_path.as_bytes() == b.rel_path.as_bytes());

        self.files
            .as_mut_slice()
            .sort_unstable_by(|a, b| a.rel_path.as_bytes().cmp(b.rel_path.as_bytes()));
        self.files
            .dedup_by(|a, b| a.rel_path.as_bytes() == b.rel_path.as_bytes());

        // 2. Intern project buckets in deterministic sorted order.
        u32::try_from(self.files.len()).map_err(|_| IndexError::CorruptLayout("file_count"))?;
        let mut buckets = BucketTable::new(alloc)?;
        for d in self.dirs.iter() {
            buckets.intern(d.project_bucket.as_str())?;
        }
        for f in self.files.iter() {
            buckets.intern(f.project_bucket.as_str())?;
        }

        // 3. Pass 1 (L2-resident): compute exact `df` and exact delta-varint byte length per dense trigram!
        let mut df = index_buffer(0u32, TRIGRAM_SPACE, alloc)?;
        let mut last_id = index_buffer(0u32, TRIGRAM_SPACE, alloc)?;
        let mut byte_len = index_buffer(0u32, TRIGRAM_SPACE, alloc)?;

        let mut always_scan_ids = OwnVec::new_in(alloc);
        let mut total_doc_len_sum = 0u64;
        let mut total_files_indexed = 0u64;

        let df_s = df.as_mut_slice();
        let last_s = last_id.as_mut_slice();
        let blen_s = byte_len.as_mut_slice();
        let pool = self.trigram_pool.as_slice();

        for (fid_usize, f) in self.files.iter().enumerate() {
            let fid = u32::try_from(fid_usize).map_err(|_| IndexError::CorruptLayout("file_count > u32::MAX"))?;
            if f.content_indexed {
                total_files_indexed += 1;
                total_doc_len_sum += f.doc_len_approx as u64;
            }
            if f.always_scan {
                always_scan_ids.try_push(fid).map_err(|_| IndexError::AllocFailed)?;
            }
            for &tid in f.trigrams(pool)? {
                let idx = usize::from(tid);
                let invalid = IndexError::CorruptLayout("invalid dense trigram");
                let count = df_s.get_mut(idx).ok_or(invalid)?;
                let last = last_s.get_mut(idx).ok_or(invalid)?;
                let len = blen_s.get_mut(idx).ok_or(invalid)?;
                if *count != 0 && *last == fid {
                    return Err(IndexError::CorruptLayout("duplicate file trigram"));
                }
                let delta = if *count == 0 { fid } else { fid - *last - 1 };
                *len = len
                    .checked_add(varint_len_u32(delta))
                    .ok_or(IndexError::CorruptLayout("posting list byte len overflow"))?;
                *last = fid;
                *count += 1;
            }
        }

        // 4. Compute exact posting offsets & trigram table (already strictly sorted by packed key!).
        let mut trigram_count = 0u32;
        let mut postings_total = 0u64;
        let mut posting_off = index_buffer(0u64, TRIGRAM_SPACE, alloc)?;
        let mut cursor = index_buffer(0usize, TRIGRAM_SPACE, alloc)?;

        for (dense, ((&d, &bl), (poff, cur))) in df
            .iter()
            .zip(byte_len.iter())
            .zip(posting_off.as_mut_slice().iter_mut().zip(cursor.as_mut_slice().iter_mut()))
            .enumerate()
        {
            let _ = dense;
            if d > 0 {
                *poff = postings_total;
                *cur = usize::try_from(postings_total)
                    .map_err(|_| IndexError::CorruptLayout("postings size overflow"))?;
                postings_total = postings_total
                    .checked_add(bl as u64)
                    .ok_or(IndexError::CorruptLayout("postings total overflow"))?;
                trigram_count += 1;
            }
        }

        // 5. Pass 2: scatter delta-varint postings directly into one exact-sized flat buffer!
        let postings_total_usize =
            usize::try_from(postings_total).map_err(|_| IndexError::CorruptLayout("postings size overflow"))?;
        check_snapshot_size(postings_total_usize)?;
        let mut postings_bytes = index_buffer(0u8, postings_total_usize, alloc)?;
        let mut seen_count = index_buffer(0u32, TRIGRAM_SPACE, alloc)?;
        last_id.as_mut_slice().fill(0);

        let pbytes = postings_bytes.as_mut_slice();
        let seen_s = seen_count.as_mut_slice();
        let last_s = last_id.as_mut_slice();
        let cur_s = cursor.as_mut_slice();

        for (fid_usize, f) in self.files.iter().enumerate() {
            let fid = u32::try_from(fid_usize).map_err(|_| IndexError::CorruptLayout("file_count"))?;
            for &tid in f.trigrams(pool)? {
                let idx = usize::from(tid);
                let invalid = IndexError::CorruptLayout("invalid dense trigram");
                let count = seen_s.get_mut(idx).ok_or(invalid)?;
                let last = last_s.get_mut(idx).ok_or(invalid)?;
                let cur = cur_s.get_mut(idx).ok_or(invalid)?;
                let delta = if *count == 0 { fid } else { fid - *last - 1 };
                let dst = pbytes.get_mut(*cur..).ok_or(IndexError::CorruptLayout("posting cursor"))?;
                *cur += write_varint_u32_into(delta, dst)?;
                *last = fid;
                *count += 1;
            }
        }

        // 6. Serialize all sections into one contiguous buffer + trailing BLAKE3 checksum.
        let mut trigram_entries = OwnVec::new_in(alloc);
        trigram_entries.try_reserve(trigram_count as usize).map_err(|_| IndexError::AllocFailed)?;
        for (dense, ((&d, &poff), &bl)) in df
            .iter()
            .zip(posting_off.iter())
            .zip(byte_len.iter())
            .enumerate()
        {
            if d > 0 {
                let tid = u16::try_from(dense).map_err(|_| IndexError::CorruptLayout("invalid dense trigram"))?;
                trigram_entries.try_push(TrigramWireEntry {
                    trigram: dense_to_packed(tid),
                    df: d,
                    posting_off: poff,
                    posting_len: bl,
                }).map_err(|_| IndexError::AllocFailed)?;
            }
        }

        serialize_bfx1(
            SerializeInputs {
                root_hash: self.root_hash,
                config: self.config,
                built_at_secs: self.built_at_secs,
                total_doc_len_sum,
                total_files_indexed,
                buckets: &buckets,
                dirs: self.dirs.as_slice(),
                files: self.files.as_slice(),
                always_scan_ids: always_scan_ids.as_slice(),
                trigram_entries: trigram_entries.as_slice(),
                postings_bytes: postings_bytes.as_slice(),
            },
            alloc,
        )
    }
}

// ============================================================================
// Incremental Update Engine (Zero Reads of Unchanged Files!)
// ============================================================================

/// Metadata for an unchanged file carried forward from `old_view` without re-reading disk bytes.
#[derive(Debug)]
pub struct KeptFileInput<'a> {
    pub old_file_id: u32,
    pub rel_path: OwnString<SharedAlloc<'a>>,
    pub project_bucket: OwnString<SharedAlloc<'a>>,
    pub depth: u16,
    pub size: u64,
    pub mtime_secs: u64,
    pub file_class: FileClass,
    pub doc_len_approx: u32,
    pub always_scan: bool,
    pub content_indexed: bool,
}

/// Metadata + newly extracted trigrams for an added or modified file.
#[derive(Debug)]
pub struct ChangedFileInput<'a> {
    pub rel_path: OwnString<SharedAlloc<'a>>,
    pub project_bucket: OwnString<SharedAlloc<'a>>,
    pub depth: u16,
    pub size: u64,
    pub mtime_secs: u64,
    pub file_class: FileClass,
    pub doc_len_approx: u32,
    pub always_scan: bool,
    pub content_indexed: bool,
    pub trigrams: OwnVec<u16, SharedAlloc<'a>>,
}

/// Incrementally updates `old_view` with new directories, unchanged kept files, and added/modified
/// files, producing a byte-for-byte deterministic `BFX1` index without re-reading unchanged files!
pub fn update_index_incremental<'a>(
    old_view: &IndexView<'_>,
    built_at_secs: u64,
    mut new_dirs: OwnVec<DirInput<'a>, SharedAlloc<'a>>,
    kept_files: OwnVec<KeptFileInput<'a>, SharedAlloc<'a>>,
    changed_files: OwnVec<ChangedFileInput<'a>, SharedAlloc<'a>>,
    alloc: SharedAlloc<'a>,
) -> Result<(OwnVec<u8, SharedAlloc<'a>>, IndexHeader), IndexError> {
    old_view.verify_all_chunks()?;
    // 1. Sort & deduplicate new directories deterministically.
    new_dirs
        .as_mut_slice()
        .sort_unstable_by(|a, b| a.rel_path.as_bytes().cmp(b.rel_path.as_bytes()));
    new_dirs
        .dedup_by(|a, b| a.rel_path.as_bytes() == b.rel_path.as_bytes());

    // 2. Merge kept + changed files into one sorted table and build monotonic `old_to_new` map.
    enum MergeFileKind<'a> {
        Kept { old_file_id: u32 },
        Changed { trigrams: OwnVec<u16, SharedAlloc<'a>> },
    }
    struct MergedFile<'a> {
        rel_path: OwnString<SharedAlloc<'a>>,
        project_bucket: OwnString<SharedAlloc<'a>>,
        depth: u16,
        size: u64,
        mtime_secs: u64,
        file_class: FileClass,
        doc_len_approx: u32,
        always_scan: bool,
        content_indexed: bool,
        kind: MergeFileKind<'a>,
    }

    let mut merged: OwnVec<MergedFile<'a>, SharedAlloc<'a>> = OwnVec::new_in(alloc);
    let count = kept_files.len().checked_add(changed_files.len())
        .ok_or(IndexError::CorruptLayout("merged file count"))?;
    merged.try_reserve(count).map_err(|_| IndexError::AllocFailed)?;
    for kf in kept_files.into_iter() {
        merged.try_push(MergedFile {
            rel_path: kf.rel_path,
            project_bucket: kf.project_bucket,
            depth: kf.depth,
            size: kf.size,
            mtime_secs: kf.mtime_secs,
            file_class: kf.file_class,
            doc_len_approx: kf.doc_len_approx,
            always_scan: kf.always_scan,
            content_indexed: kf.content_indexed,
            kind: MergeFileKind::Kept { old_file_id: kf.old_file_id },
        }).map_err(|_| IndexError::AllocFailed)?;
    }
    for cf in changed_files.into_iter() {
        merged.try_push(MergedFile {
            rel_path: cf.rel_path,
            project_bucket: cf.project_bucket,
            depth: cf.depth,
            size: cf.size,
            mtime_secs: cf.mtime_secs,
            file_class: cf.file_class,
            doc_len_approx: cf.doc_len_approx,
            always_scan: cf.always_scan,
            content_indexed: cf.content_indexed,
            kind: MergeFileKind::Changed { trigrams: cf.trigrams },
        }).map_err(|_| IndexError::AllocFailed)?;
    }
    merged
        .as_mut_slice()
        .sort_unstable_by(|a, b| a.rel_path.as_bytes().cmp(b.rel_path.as_bytes()));
    merged.dedup_by(|a, b| a.rel_path.as_bytes() == b.rel_path.as_bytes());

    u32::try_from(merged.len()).map_err(|_| IndexError::CorruptLayout("file_count"))?;
    let mut old_to_new = index_buffer(u32::MAX, old_view.file_count(), alloc)?;
    let mut previous_kept = None;
    let mut changed_pairs: OwnVec<(u32, u32), SharedAlloc<'a>> = OwnVec::new_in(alloc); // (packed_trigram, new_fid)
    let mut always_scan_ids = OwnVec::new_in(alloc);
    let mut total_doc_len_sum = 0u64;
    let mut total_files_indexed = 0u64;
    let mut buckets = BucketTable::new(alloc)?;
    for d in new_dirs.iter() {
        buckets.intern(d.project_bucket.as_str())?;
    }

    let mut pending_files: OwnVec<PendingFile<'a>, SharedAlloc<'a>> = OwnVec::new_in(alloc);
    pending_files.try_reserve(merged.len()).map_err(|_| IndexError::AllocFailed)?;

    for (new_fid_usize, f) in merged.into_iter().enumerate() {
        let new_fid =
            u32::try_from(new_fid_usize).map_err(|_| IndexError::CorruptLayout("file_count > u32::MAX"))?;
        buckets.intern(f.project_bucket.as_str())?;
        if f.content_indexed {
            total_files_indexed += 1;
            total_doc_len_sum += f.doc_len_approx as u64;
        }
        if f.always_scan {
            always_scan_ids.try_push(new_fid).map_err(|_| IndexError::AllocFailed)?;
        }
        match f.kind {
            MergeFileKind::Kept { old_file_id } => {
                let previous = old_view.file(old_file_id).ok_or(IndexError::CorruptLayout("invalid kept file ID"))?;
                if previous.content_indexed != f.content_indexed || previous.always_scan != f.always_scan {
                    return Err(IndexError::CorruptLayout("kept file flags changed"));
                }
                if previous_kept.is_some_and(|prev| prev >= old_file_id) {
                    return Err(IndexError::CorruptLayout("kept file IDs not strictly increasing"));
                }
                previous_kept = Some(old_file_id);
                *old_to_new.as_mut_slice().get_mut(old_file_id as usize)
                    .ok_or(IndexError::CorruptLayout("invalid kept file ID"))? = new_fid;
            }
            MergeFileKind::Changed { trigrams } => {
                validate_file_postings(f.content_indexed, f.always_scan, trigrams.as_slice())?;
                for &dense in trigrams.iter() {
                    if usize::from(dense) >= TRIGRAM_SPACE {
                        return Err(IndexError::CorruptLayout("invalid dense trigram"));
                    }
                    changed_pairs.try_push((dense_to_packed(dense), new_fid))
                        .map_err(|_| IndexError::AllocFailed)?;
                }
            }
        }
        pending_files.try_push(PendingFile {
            rel_path: f.rel_path,
            project_bucket: f.project_bucket,
            depth: f.depth,
            size: f.size,
            mtime_secs: f.mtime_secs,
            file_class: f.file_class,
            doc_len_approx: f.doc_len_approx,
            always_scan: f.always_scan,
            content_indexed: f.content_indexed,
            tri_start: 0,
            tri_len: 0,
        }).map_err(|_| IndexError::AllocFailed)?;
    }

    // Sort changed `(packed_trigram, new_fid)` pairs so 2-way merge streams in exact wire order!
    changed_pairs.as_mut_slice().sort_unstable();
    changed_pairs.dedup_by(|a, b| a == b);

    // 3. Single-pass 2-way merge over `old_view`'s sorted trigram table + `changed_pairs`!
    let mut trigram_entries: OwnVec<TrigramWireEntry, SharedAlloc<'a>> = OwnVec::new_in(alloc);
    trigram_entries.try_reserve(old_view.trigram_count()).map_err(|_| IndexError::AllocFailed)?;
    let mut postings_bytes: OwnVec<u8, SharedAlloc<'a>> = OwnVec::new_in(alloc);
    check_snapshot_size(old_view.postings_bytes.len())?;
    postings_bytes.try_reserve(old_view.postings_bytes.len()).map_err(|_| IndexError::AllocFailed)?;

    let o2n = old_to_new.as_slice();
    let cpairs = changed_pairs.as_slice();
    let old_tcount = old_view.trigram_count();
    let mut oi = 0usize;
    let mut ci = 0usize;

    while oi < old_tcount || ci < cpairs.len() {
        let old_key = if oi < old_tcount {
            old_view.raw_trigram_entry(oi).ok_or(IndexError::CorruptLayout("old trigram entry"))?.0
        } else {
            u32::MAX
        };
        let chg_key = cpairs.get(ci).map(|&(k, _)| k).unwrap_or(u32::MAX);
        let key = old_key.min(chg_key);
        if key == u32::MAX {
            break;
        }

        let start_off = postings_bytes.len();
        let mut df = 0u32;
        let mut prev_written = 0u32;
        let mut has_prev = false;

        let mut emit = |fid: u32, pbuf: &mut OwnVec<u8, SharedAlloc<'a>>| {
            if has_prev && fid == prev_written {
                return Ok(());
            }
            let delta = if !has_prev { fid } else { fid - prev_written - 1 };
            push_varint_u32(delta, pbuf)?;
            prev_written = fid;
            has_prev = true;
            df += 1;
            Ok::<(), IndexError>(())
        };

        let mut old_iter_opt = if old_key == key {
            let entry = old_view.raw_trigram_entry(oi);
            oi += 1;
            entry.map(|(_, old_df, slice)| IndexView::decode_postings(slice, old_df))
        } else {
            None
        };

        let chg_start = ci;
        if chg_key == key {
            while cpairs.get(ci).is_some_and(|pair| pair.0 == key) {
                ci += 1;
            }
        }
        let chg_slice = cpairs.get(chg_start..ci).ok_or(IndexError::CorruptLayout("changed postings"))?;

        // 2-way merge remapped old postings (strictly monotonic!) with `chg_slice`.
        let mut next_old = old_iter_opt.as_mut().and_then(|it| next_mapped_id(it, o2n));
        let mut cpos = 0usize;

        while next_old.is_some() || cpos < chg_slice.len() {
            match (next_old, chg_slice.get(cpos).map(|&(_, id)| id)) {
                (Some(oid), Some(cid)) => {
                    if oid <= cid {
                        emit(oid, &mut postings_bytes)?;
                        next_old = old_iter_opt.as_mut().and_then(|it| next_mapped_id(it, o2n));
                        if oid == cid {
                            cpos += 1;
                        }
                    } else {
                        emit(cid, &mut postings_bytes)?;
                        cpos += 1;
                    }
                }
                (Some(oid), None) => {
                    emit(oid, &mut postings_bytes)?;
                    next_old = old_iter_opt.as_mut().and_then(|it| next_mapped_id(it, o2n));
                }
                (None, Some(cid)) => {
                    emit(cid, &mut postings_bytes)?;
                    cpos += 1;
                }
                (None, None) => break,
            }
        }

        if df > 0 {
            let len = u32::try_from(postings_bytes.len() - start_off)
                .map_err(|_| IndexError::CorruptLayout("posting list byte len overflow"))?;
            trigram_entries.try_push(TrigramWireEntry {
                trigram: key,
                df,
                posting_off: start_off as u64,
                posting_len: len,
            }).map_err(|_| IndexError::AllocFailed)?;
        }
    }

    serialize_bfx1(
        SerializeInputs {
            root_hash: old_view.header.root_hash,
            config: old_view.header.config,
            built_at_secs,
            total_doc_len_sum,
            total_files_indexed,
            buckets: &buckets,
            dirs: new_dirs.as_slice(),
            files: pending_files.as_slice(),
            always_scan_ids: always_scan_ids.as_slice(),
            trigram_entries: trigram_entries.as_slice(),
            postings_bytes: postings_bytes.as_slice(),
        },
        alloc,
    )
}

#[inline]
fn next_mapped_id(iter: &mut PostingIter<'_>, old_to_new: &[u32]) -> Option<u32> {
    for old_id in iter.by_ref() {
        if let Some(&mapped) = old_to_new.get(old_id as usize) {
            if mapped != u32::MAX {
                return Some(mapped);
            }
        }
    }
    None
}

// ============================================================================
// Wire Serialization Helpers
// ============================================================================

struct BucketTable<'a> {
    map: Map<OwnString<SharedAlloc<'a>>, u32, FixedState, SharedAlloc<'a>>,
    offsets: OwnVec<(u32, u32), SharedAlloc<'a>>,
    bytes: OwnVec<u8, SharedAlloc<'a>>,
    alloc: SharedAlloc<'a>,
}

impl<'a> BucketTable<'a> {
    fn new(alloc: SharedAlloc<'a>) -> Result<Self, IndexError> {
        Ok(Self {
            map: Map::try_new(MapOpts { hasher: FixedState, alloc, capacity: Some(64) })
                .map_err(|_| IndexError::AllocFailed)?,
            offsets: OwnVec::new_in(alloc),
            bytes: OwnVec::new_in(alloc),
            alloc,
        })
    }

    fn intern(&mut self, s: &str) -> Result<(), IndexError> {
        if s.len() > usize::from(u16::MAX) {
            return Err(IndexError::CorruptLayout("oversized project bucket"));
        }
        let mut probe = OwnString::new_in(self.alloc);
        probe.try_push_str(s).map_err(|_| IndexError::AllocFailed)?;
        if self.map.get(&probe).is_some() {
            return Ok(());
        }
        let invalid = IndexError::CorruptLayout("bucket arena exceeds 4 GiB");
        let id = u32::try_from(self.offsets.len()).map_err(|_| IndexError::CorruptLayout("bucket_count"))?;
        let off = u32::try_from(self.bytes.len()).map_err(|_| invalid)?;
        let len = u32::try_from(s.len()).map_err(|_| invalid)?;
        off.checked_add(len).ok_or(invalid)?;
        self.bytes.try_extend_from_slice(s.as_bytes()).map_err(|_| IndexError::AllocFailed)?;
        self.offsets.try_push((off, len)).map_err(|_| IndexError::AllocFailed)?;
        self.map.try_reserve(1).map_err(|_| IndexError::AllocFailed)?;
        let _ = self.map.insert(probe, id);
        Ok(())
    }

    fn lookup(&self, s: &str) -> Result<u32, IndexError> {
        let mut probe = OwnString::new_in(self.alloc);
        probe.try_push_str(s).map_err(|_| IndexError::AllocFailed)?;
        self.map.get(&probe).copied().ok_or(IndexError::CorruptLayout("unknown bucket"))
    }
}

#[derive(Clone, Copy)]
struct TrigramWireEntry {
    trigram: u32,
    df: u32,
    posting_off: u64,
    posting_len: u32,
}

struct SerializeInputs<'s, 'a> {
    root_hash: [u8; 32],
    config: IndexConfig,
    built_at_secs: u64,
    total_doc_len_sum: u64,
    total_files_indexed: u64,
    buckets: &'s BucketTable<'a>,
    dirs: &'s [DirInput<'a>],
    files: &'s [PendingFile<'a>],
    always_scan_ids: &'s [u32],
    trigram_entries: &'s [TrigramWireEntry],
    postings_bytes: &'s [u8],
}

fn serialize_bfx1<'a>(
    inp: SerializeInputs<'_, 'a>,
    alloc: SharedAlloc<'a>,
) -> Result<(OwnVec<u8, SharedAlloc<'a>>, IndexHeader), IndexError> {
    let overflow = IndexError::CorruptLayout("index size overflow");
    let dir_path_bytes_len = inp.dirs.iter().try_fold(0usize, |n, d| n.checked_add(d.rel_path.len())).ok_or(overflow)?;
    let file_path_bytes_len = inp.files.iter().try_fold(0usize, |n, f| n.checked_add(f.rel_path.len())).ok_or(overflow)?;
    if u32::try_from(dir_path_bytes_len).is_err() || u32::try_from(file_path_bytes_len).is_err() {
        return Err(IndexError::CorruptLayout("path arena exceeds 4 GiB"));
    }

    let bucket_count = u32::try_from(inp.buckets.offsets.len()).map_err(|_| IndexError::CorruptLayout("bucket_count"))?;
    let dir_count = u32::try_from(inp.dirs.len()).map_err(|_| IndexError::CorruptLayout("dir_count"))?;
    let file_count = u32::try_from(inp.files.len()).map_err(|_| IndexError::CorruptLayout("file_count"))?;
    let trigram_count = u32::try_from(inp.trigram_entries.len()).map_err(|_| IndexError::CorruptLayout("trigram_count"))?;
    let always_scan_count =
        u32::try_from(inp.always_scan_ids.len()).map_err(|_| IndexError::CorruptLayout("always_scan_count"))?;

    let mut payload_size = HEADER_LEN;
    for (count, width) in [
        (inp.buckets.offsets.len(), BUCKET_ENTRY_LEN),
        (inp.buckets.bytes.len(), 1),
        (inp.dirs.len(), DIR_ENTRY_LEN),
        (dir_path_bytes_len, 1),
        (inp.files.len(), FILE_ENTRY_LEN),
        (file_path_bytes_len, 1),
        (inp.always_scan_ids.len(), ALWAYS_SCAN_ENTRY_LEN),
        (inp.trigram_entries.len(), TRIGRAM_ENTRY_LEN),
        (inp.postings_bytes.len(), 1),
    ] {
        let section_size = count.checked_mul(width).ok_or(overflow)?;
        payload_size = payload_size.checked_add(section_size).ok_or(overflow)?;
    }
    let chunk_count = payload_size.div_ceil(CHECKSUM_CHUNK_SIZE);
    let bucket_budget = payload_size - inp.postings_bytes.len();
    inp.dirs.iter().map(|dir| dir.project_bucket.len())
        .chain(inp.files.iter().map(|file| file.project_bucket.len()))
        .try_fold(bucket_budget, |remaining, len| remaining.checked_sub(len))
        .ok_or(IndexError::CorruptLayout("expanded project buckets exceed metadata size"))?;
    let chunk_count_u32 = u32::try_from(chunk_count).map_err(|_| IndexError::CorruptLayout("chunk_count"))?;
    let table_size = chunk_count.checked_mul(CHECKSUM_LEN).ok_or(overflow)?;
    let total_size = payload_size.checked_add(table_size)
        .and_then(|size| size.checked_add(FOOTER_LEN)).ok_or(overflow)?;

    check_snapshot_size(total_size)?;
    let mut out = OwnVec::try_with_capacity_in(total_size, alloc).map_err(|_| IndexError::AllocFailed)?;

    // Header (144 bytes)
    out.try_extend_from_slice(&INDEX_MAGIC).map_err(|_| IndexError::AllocFailed)?;
    push_u32(&mut out, INDEX_VERSION)?;
    push_u32(&mut out, inp.config.to_flags())?;
    push_u32(&mut out, inp.config.max_depth)?;
    push_u64(&mut out, inp.config.max_file_size)?;
    push_u64(&mut out, inp.built_at_secs)?;
    out.try_extend_from_slice(&inp.root_hash).map_err(|_| IndexError::AllocFailed)?;
    push_u32(&mut out, bucket_count)?;
    push_u32(&mut out, dir_count)?;
    push_u32(&mut out, file_count)?;
    push_u32(&mut out, trigram_count)?;
    push_u32(&mut out, always_scan_count)?;
    push_u32(&mut out, chunk_count_u32)?;
    push_u64(&mut out, inp.total_doc_len_sum)?;
    push_u64(&mut out, inp.total_files_indexed)?;
    push_u64(&mut out, inp.buckets.bytes.len() as u64)?;
    push_u64(&mut out, dir_path_bytes_len as u64)?;
    push_u64(&mut out, file_path_bytes_len as u64)?;
    push_u64(&mut out, inp.postings_bytes.len() as u64)?;
    push_u32(&mut out, u32::try_from(CHECKSUM_CHUNK_SIZE).map_err(|_| overflow)?)?;
    push_u32(&mut out, 0)?;
    if out.len() != HEADER_LEN {
        return Err(IndexError::CorruptLayout("header size mismatch"));
    }

    // 1. Buckets
    for &(off, len) in inp.buckets.offsets.iter() {
        push_u32(&mut out, off)?;
        push_u32(&mut out, len)?;
    }
    out.try_extend_from_slice(inp.buckets.bytes.as_slice()).map_err(|_| IndexError::AllocFailed)?;

    // 2. Dirs
    let mut dir_off = 0u32;
    for d in inp.dirs.iter() {
        validate_relative_path(d.rel_path.as_str(), d.depth)?;
        let plen = u16::try_from(d.rel_path.len()).map_err(|_| IndexError::CorruptLayout("dir path > 64 KiB"))?;
        let bid = inp.buckets.lookup(d.project_bucket.as_str())?;
        let flags = if d.is_project_root { DIR_FLAG_PROJECT_ROOT } else { 0 };
        push_u32(&mut out, dir_off)?;
        push_u16(&mut out, plen)?;
        push_u16(&mut out, d.depth)?;
        push_u32(&mut out, bid)?;
        push_u32(&mut out, flags)?;
        push_u64(&mut out, d.dir_mtime_secs)?;
        dir_off = dir_off.checked_add(u32::from(plen)).ok_or(overflow)?;
    }
    for d in inp.dirs.iter() {
        out.try_extend_from_slice(d.rel_path.as_bytes()).map_err(|_| IndexError::AllocFailed)?;
    }

    // 3. Files
    let mut file_off = 0u32;
    for f in inp.files.iter() {
        validate_relative_path(f.rel_path.as_str(), f.depth)?;
        let plen = u16::try_from(f.rel_path.len()).map_err(|_| IndexError::CorruptLayout("file path > 64 KiB"))?;
        let bid = inp.buckets.lookup(f.project_bucket.as_str())?;
        let mut flags = 0u8;
        if f.always_scan {
            flags |= FILE_FLAG_ALWAYS_SCAN;
        }
        if f.content_indexed {
            flags |= FILE_FLAG_CONTENT_INDEXED;
        }
        push_u32(&mut out, file_off)?;
        push_u16(&mut out, plen)?;
        push_u16(&mut out, f.depth)?;
        push_u32(&mut out, bid)?;
        out.try_push(f.file_class.to_u8()).map_err(|_| IndexError::AllocFailed)?;
        out.try_push(flags).map_err(|_| IndexError::AllocFailed)?;
        push_u16(&mut out, 0)?;
        push_u32(&mut out, f.doc_len_approx)?;
        push_u64(&mut out, f.size)?;
        push_u64(&mut out, f.mtime_secs)?;
        file_off = file_off.checked_add(u32::from(plen)).ok_or(overflow)?;
    }
    for f in inp.files.iter() {
        out.try_extend_from_slice(f.rel_path.as_bytes()).map_err(|_| IndexError::AllocFailed)?;
    }

    // 4. Always-scan IDs
    for &id in inp.always_scan_ids.iter() {
        push_u32(&mut out, id)?;
    }

    // 5. Trigram table + delta-varint postings
    for te in inp.trigram_entries.iter() {
        push_u32(&mut out, te.trigram)?;
        push_u32(&mut out, te.df)?;
        push_u64(&mut out, te.posting_off)?;
        push_u32(&mut out, te.posting_len)?;
    }
    out.try_extend_from_slice(inp.postings_bytes).map_err(|_| IndexError::AllocFailed)?;

    // 6. Per-1-MiB-chunk Merkle digest table + footer (`chunk_count: u32` + 32-byte Merkle root)
    if out.len() != payload_size {
        return Err(IndexError::CorruptLayout("payload size mismatch"));
    }
    let mut chunk_table_buf = OwnVec::try_with_capacity_in(table_size, alloc)
        .map_err(|_| IndexError::AllocFailed)?;
    for chunk in out.as_slice().chunks(CHECKSUM_CHUNK_SIZE) {
        let h = blaze_blake3::hash(chunk);
        chunk_table_buf.try_extend_from_slice(&h).map_err(|_| IndexError::AllocFailed)?;
    }
    let root_digest = combine_chunk_table_bytes(chunk_table_buf.as_slice());
    out.try_extend_from_slice(chunk_table_buf.as_slice()).map_err(|_| IndexError::AllocFailed)?;
    push_u32(&mut out, chunk_count_u32)?;
    out.try_extend_from_slice(&root_digest).map_err(|_| IndexError::AllocFailed)?;
    if out.len() != total_size {
        return Err(IndexError::CorruptLayout("index size mismatch"));
    }

    let header = IndexHeader {
        version: INDEX_VERSION,
        config: inp.config,
        built_at_secs: inp.built_at_secs,
        root_hash: inp.root_hash,
        bucket_count,
        dir_count,
        file_count,
        trigram_count,
        always_scan_count,
        total_doc_len_sum: inp.total_doc_len_sum,
        total_files_indexed: inp.total_files_indexed,
    };

    Ok((out, header))
}

#[inline(always)]
fn push_u16(out: &mut OwnVec<u8, SharedAlloc<'_>>, v: u16) -> Result<(), IndexError> {
    out.try_extend_from_slice(&v.to_le_bytes()).map_err(|_| IndexError::AllocFailed)
}

#[inline(always)]
fn push_u32(out: &mut OwnVec<u8, SharedAlloc<'_>>, v: u32) -> Result<(), IndexError> {
    out.try_extend_from_slice(&v.to_le_bytes()).map_err(|_| IndexError::AllocFailed)
}

#[inline(always)]
fn push_u64(out: &mut OwnVec<u8, SharedAlloc<'_>>, v: u64) -> Result<(), IndexError> {
    out.try_extend_from_slice(&v.to_le_bytes()).map_err(|_| IndexError::AllocFailed)
}

#[inline(always)]
const fn varint_len_u32(v: u32) -> u32 {
    if v < (1 << 7) {
        1
    } else if v < (1 << 14) {
        2
    } else if v < (1 << 21) {
        3
    } else if v < (1 << 28) {
        4
    } else {
        5
    }
}

#[inline(always)]
fn write_varint_u32_into(mut v: u32, dst: &mut [u8]) -> Result<usize, IndexError> {
    let mut written = 0usize;
    for slot in dst.iter_mut() {
        if v < 0x80 {
            *slot = v.to_le_bytes()[0];
            return Ok(written + 1);
        }
        *slot = v.to_le_bytes()[0] | 0x80;
        v >>= 7;
        written += 1;
    }
    Err(IndexError::CorruptLayout("short posting buffer"))
}

#[inline(always)]
fn push_varint_u32(v: u32, out: &mut OwnVec<u8, SharedAlloc<'_>>) -> Result<(), IndexError> {
    let mut buf = [0u8; 5];
    let n = write_varint_u32_into(v, &mut buf)?;
    let encoded = buf.get(..n).ok_or(IndexError::CorruptLayout("varint length"))?;
    check_snapshot_size(out.len().saturating_add(n))?;
    out.try_extend_from_slice(encoded).map_err(|_| IndexError::AllocFailed)
}

#[inline]
fn read_u32_le(bytes: &[u8], off: usize) -> Result<u32, IndexError> {
    let word = bytes.get(off..).and_then(|s| s.first_chunk::<4>()).ok_or(IndexError::Truncated)?;
    Ok(u32::from_le_bytes(*word))
}

#[inline]
fn read_u64_le(bytes: &[u8], off: usize) -> Result<u64, IndexError> {
    let word = bytes.get(off..).and_then(|s| s.first_chunk::<8>()).ok_or(IndexError::Truncated)?;
    Ok(u64::from_le_bytes(*word))
}

/// Verify one payload chunk against its entry in an authenticated digest table.
#[inline]
fn verify_chunk_raw(raw_payload: &[u8], chunk_table: &[u8], chunk_idx: usize) -> Result<(), IndexError> {
    let start = chunk_idx
        .checked_mul(CHECKSUM_CHUNK_SIZE)
        .ok_or(IndexError::CorruptLayout("chunk offset overflow"))?;
    if start >= raw_payload.len() {
        return Err(IndexError::CorruptLayout("chunk offset out of bounds"));
    }
    let end = start.saturating_add(CHECKSUM_CHUNK_SIZE).min(raw_payload.len());
    let expected = chunk_idx.checked_mul(CHECKSUM_LEN)
        .and_then(|off| chunk_table.get(off..))
        .and_then(|tail| tail.get(..CHECKSUM_LEN))
        .ok_or(IndexError::CorruptLayout("chunk_table out of bounds"))?;
    let actual = blaze_blake3::hash(raw_payload.get(start..end).ok_or(IndexError::Truncated)?);
    if actual.as_slice() != expected {
        return Err(IndexError::ChecksumMismatch);
    }
    Ok(())
}

#[inline]
fn take_section<'buf>(
    bytes: &'buf [u8],
    cursor: &mut usize,
    len: usize,
    payload_end: usize,
    name: &'static str,
) -> Result<&'buf [u8], IndexError> {
    let end = cursor.checked_add(len).ok_or(IndexError::CorruptLayout(name))?;
    if end > payload_end {
        return Err(IndexError::CorruptLayout(name));
    }
    let slice = bytes.get(*cursor..end).ok_or(IndexError::Truncated)?;
    *cursor = end;
    Ok(slice)
}

// ============================================================================
// Pure sans-IO background refresh lockfile codec & staleness rules
// ============================================================================

/// Fixed-width ASCII lockfile payload size (allows single-syscall `pwrite` at offset 0
/// without trailing garbage bytes when handing off lock ownership from parent to child).
pub const REFRESH_LOCK_PAYLOAD_LEN: usize = 64;

/// Maximum lifetime of a background refresh lock before it is reaped as stale (10 minutes).
pub const REFRESH_LOCK_MAX_AGE_SECS: u64 = 600;

/// Grace window before an empty/unparseable lockfile is treated as stale (avoids racing a
/// sibling process between `O_CREAT | O_EXCL` and its initial PID write).
pub const REFRESH_LOCK_EMPTY_GRACE_SECS: u64 = 5;

/// Parsed contents of `<index_path>.refresh.lock`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RefreshLockPayload {
    pub pid: u32,
    pub created_at_secs: u64,
}

/// Encodes `(pid, created_at_secs)` into a fixed 64-byte ASCII buffer suitable for atomic `pwrite`.
pub fn format_refresh_lock_payload(pid: u32, created_at_secs: u64) -> [u8; REFRESH_LOCK_PAYLOAD_LEN] {
    let mut buf = [b' '; REFRESH_LOCK_PAYLOAD_LEN];
    buf[REFRESH_LOCK_PAYLOAD_LEN - 1] = b'\n';
    let mut pid_buf = [0u8; 24];
    let mut ts_buf = [0u8; 24];
    let payload = b"pid=".iter()
        .chain(write_u64_ascii(u64::from(pid), &mut pid_buf))
        .chain(b"\ncreated_at=")
        .chain(write_u64_ascii(created_at_secs, &mut ts_buf))
        .chain(b"\n");
    for (slot, &byte) in buf.iter_mut().zip(payload) {
        *slot = byte;
    }
    buf
}

/// Parses a `<index_path>.refresh.lock` payload written by [`format_refresh_lock_payload`].
pub fn parse_refresh_lock_payload(bytes: &[u8]) -> Option<RefreshLockPayload> {
    let text = core::str::from_utf8(bytes).ok()?;
    let mut pid: Option<u32> = None;
    let mut created_at_secs: Option<u64> = None;
    for raw_line in text.lines() {
        let line = raw_line.trim();
        if let Some(rest) = line.strip_prefix("pid=") {
            pid = rest.trim().parse::<u32>().ok();
        } else if let Some(rest) = line.strip_prefix("created_at=") {
            created_at_secs = rest.trim().parse::<u64>().ok();
        }
    }
    Some(RefreshLockPayload {
        pid: pid?,
        created_at_secs: created_at_secs.unwrap_or(0),
    })
}

/// Pure sans-IO staleness decision for an existing `<index_path>.refresh.lock`.
///
/// Returns `true` iff the lockfile is provably abandoned (dead PID, expired TTL, or corrupt/empty
/// beyond the creation grace window) and safe to reap before re-acquiring with `O_CREAT | O_EXCL`.
#[inline]
pub fn is_refresh_lock_stale(
    payload: Option<RefreshLockPayload>,
    pid_alive: bool,
    now_secs: u64,
    file_age_secs: u64,
    max_lock_age_secs: u64,
) -> bool {
    match payload {
        Some(p) => {
            if p.pid == 0 {
                return file_age_secs >= REFRESH_LOCK_EMPTY_GRACE_SECS;
            }
            if !pid_alive {
                return true;
            }
            if p.created_at_secs > 0 && now_secs.saturating_sub(p.created_at_secs) > max_lock_age_secs {
                return true;
            }
            file_age_secs > max_lock_age_secs
        }
        None => file_age_secs >= REFRESH_LOCK_EMPTY_GRACE_SECS,
    }
}

fn write_u64_ascii(mut v: u64, scratch: &mut [u8; 24]) -> &[u8] {
    let mut start = scratch.len();
    for digit in scratch.iter_mut().rev() {
        start -= 1;
        *digit = b'0' + (v % 10).to_le_bytes()[0];
        v /= 10;
        if v == 0 {
            break;
        }
    }
    scratch.get(start..).unwrap_or_default()
}
