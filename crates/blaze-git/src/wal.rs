//! Dual-key `.bgit` persistence codecs: `BGOB` v2 object slabs, `BGIX` v2 dual-key mmap index
//! (`B3Id` + `Oid`), `BGWL` v1 append-only write-ahead log (with bounded crash truncation &
//! compaction), and `BGWS` v1 atomic workspace superblock.
//!
//! Pure `#![no_std]` sans-IO binary encoders and zero-copy mmap readers.

#![blaze::sans_io]

use core::cmp::Ordering;

use blaze_deflate::crc32;
use blaze_git_fetch::{Kind as ObjectKind, Oid};
use blaze_own::{
    AString, AVec, Alloc, String, Vec, cap,
    planted::{NoPlant, Planted},
};
use blaze_zstd::{CompressOpts, ZstdLimits, compress_in, decompress_in};

use crate::{
    ErrorKind, GitError, GitFile,
    guarded::{Guarded, Scratch, guard},
    merkle::{B3Id, DualId, empty_tree_dual},
    plant::GitEnginePlant,
    slab::{BGIX_MAGIC, BGOB_MAGIC, SlabCodec, SlabCompression, SlabPayload, slab_header},
};

/// Magic bytes for `BGWL` v1 append-only write-ahead log (`objects/wal.bgwl`).
pub const BGWL_MAGIC: &[u8; 4] = b"BGWL";
/// Magic bytes for `BGWS` v1 atomic workspace superblock (`vfs.bgws`).
pub const BGWS_MAGIC: &[u8; 4] = b"BGWS";

/// `BGOB` v2 file header size (16 bytes).
pub const SLAB_V2_HEADER_LEN: usize = 16;
/// `BGOB` v2 / `BGWL` v1 record header size (68 bytes).
///
/// Layout:
/// - `[0..32]  b3_id: [u8; 32]`
/// - `[32..52] sha1_oid: [u8; 20]`
/// - `[52]     kind: u8` (`1=Commit, 2=Tree, 3=Blob, 4=Tag`)
/// - `[53]     codec: u8` (`0=Raw, 1=Zstd`)
/// - `[54..56] flags: u16 LE` (bit 0 = has_git_sha1)
/// - `[56..60] raw_len: u32 LE`
/// - `[60..64] stored_len: u32 LE`
/// - `[64..68] crc32: u32 LE` (CRC-32 over `hdr[0..64] || payload`)
pub const RECORD_V2_HEADER_LEN: usize = 68;
/// Record flag indicating `sha1_oid` holds the exact Git wire SHA-1 for this object.
pub const RECORD_V2_FLAG_HAS_GIT_SHA1: u16 = 1 << 0;

/// `BGWL` v1 file header size (16 bytes: `"BGWL" | version=1u32 | base_index_crc: u32 | reserved: u32`).
pub const WAL_HEADER_LEN: usize = 16;
/// Bounded WAL auto-compaction trigger: bytes (16 MiB).
pub const WAL_COMPACT_MAX_BYTES: u64 = 16 << 20;
/// Bounded WAL auto-compaction trigger: record count.
pub const WAL_COMPACT_MAX_RECORDS: u32 = 4_096;

/// `BGWS` v1 fixed header length before `head_ref[head_ref_len]` and trailing 4-byte CRC-32.
pub const BGWS_FIXED_LEN: usize = 236;
/// Flag bit in `BGWS` v1 indicating a detached HEAD (empty `head_ref`).
pub const BGWS_FLAG_DETACHED: u16 = 1 << 0;
/// Flag bit in `BGWS` v1 indicating an in-progress transaction staging workspace.
pub const BGWS_FLAG_TRANSACTION: u16 = 1 << 1;

#[inline]
const fn align8(n: usize) -> usize {
    (n + 7) & !7
}

#[inline]
fn kind_to_u8(kind: ObjectKind) -> u8 {
    match kind {
        ObjectKind::Commit => 1,
        ObjectKind::Tree => 2,
        ObjectKind::Blob => 3,
        ObjectKind::Tag => 4,
    }
}

#[inline]
fn kind_from_u8(v: u8) -> Option<ObjectKind> {
    match v {
        1 => Some(ObjectKind::Commit),
        2 => Some(ObjectKind::Tree),
        3 => Some(ObjectKind::Blob),
        4 => Some(ObjectKind::Tag),
        _ => None,
    }
}

#[inline]
fn codec_from_u8(v: u8) -> Option<SlabCodec> {
    match v {
        0 => Some(SlabCodec::Raw),
        1 => Some(SlabCodec::Zstd),
        _ => None,
    }
}

#[inline]
fn u16_le(b: &[u8], at: usize) -> u16 {
    u16::from_le_bytes([b[at], b[at + 1]])
}

#[inline]
fn u32_le(b: &[u8], at: usize) -> u32 {
    u32::from_le_bytes([b[at], b[at + 1], b[at + 2], b[at + 3]])
}

#[inline]
fn u32_be(b: &[u8], at: usize) -> u32 {
    u32::from_be_bytes([b[at], b[at + 1], b[at + 2], b[at + 3]])
}

#[inline]
fn u64_le(b: &[u8], at: usize) -> u64 {
    u64::from_le_bytes([
        b[at],
        b[at + 1],
        b[at + 2],
        b[at + 3],
        b[at + 4],
        b[at + 5],
        b[at + 6],
        b[at + 7],
    ])
}

// ---------------------------------------------------------------------------
// `BGOB` v2 68-byte record codec + slab reader/writer
// ---------------------------------------------------------------------------

/// Metadata of one dual-hashed object entry stored in a `BGOB` v2 slab or `BGWL` v1 WAL.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct DualIndexEntry {
    pub id: DualId,
    pub slab_id: u16,
    pub offset: u64,
    pub raw_len: u32,
}

/// Metrics returned by [`encode_record_v2`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct EncodedRecordV2 {
    pub id: DualId,
    pub offset: u64,
    pub raw_len: u32,
    pub stored_len: u32,
    pub padded_len: u32,
}

/// Writes the 16-byte `BGOB` v2 file header into `out`.
pub fn write_slab_v2_header(out: &mut cap::Vec<u8>) using alloc: Alloc<'_> {
    out.extend_from_slice(&slab_header(2));
}

/// Appends one 8-byte-aligned `BGOB` v2 68-byte record into `out`.
///
/// Shared by BOTH `BGOB` v2 immutable slabs AND `BGWL` v1 append-only WAL so compaction can copy
/// verified records without re-hashing!
pub fn encode_record_v2(
    id: DualId,
    kind: ObjectKind,
    body: &[u8],
    compression: SlabCompression,
    file_tag: GitFile,
    out: &mut cap::Vec<u8>,
) -> Result<EncodedRecordV2, GitError> using alloc: Alloc<'_> {
    let offset = out.len() as u64;
    encode_record(id, kind, body, compression, file_tag, offset, |bytes| {
        with alloc = alloc {
            out.extend_from_slice(bytes);
        }
    })
}

fn encode_record(
    id: DualId,
    kind: ObjectKind,
    body: &[u8],
    compression: SlabCompression,
    file_tag: GitFile,
    offset: u64,
    mut write: impl FnMut(&[u8]),
) -> Result<EncodedRecordV2, GitError> using alloc: Alloc<'_> {
    if offset >= (1u64 << 48) {
        return Err(GitError { file: file_tag, at: offset, kind: ErrorKind::BudgetExceeded });
    }
    let raw_len = u32::try_from(body.len()).map_err(|_| GitError {
        file: file_tag,
        at: offset,
        kind: ErrorKind::BudgetExceeded,
    })?;

    let mut zstd_buf = None;
    let codec = match compression {
        SlabCompression::RawOnly => SlabCodec::Raw,
        SlabCompression::AutoZstd if body.len() >= 128 => {
            match compress_in(body, CompressOpts::FAST, alloc) {
                Ok(c) if c.len() + 16 < body.len() => {
                    zstd_buf = Some(c);
                    SlabCodec::Zstd
                }
                _ => SlabCodec::Raw,
            }
        }
        SlabCompression::AutoZstd => SlabCodec::Raw,
    };
    let payload: &[u8] = zstd_buf.as_deref().unwrap_or(body);
    let stored_len = u32::try_from(payload.len()).map_err(|_| GitError {
        file: file_tag,
        at: offset,
        kind: ErrorKind::BudgetExceeded,
    })?;

    let mut hdr = [0u8; RECORD_V2_HEADER_LEN];
    hdr[0..32].copy_from_slice(&id.b3.0);
    hdr[32..52].copy_from_slice(&id.sha1.0);
    hdr[52] = kind_to_u8(kind);
    hdr[53] = codec as u8;
    hdr[54..56].copy_from_slice(&RECORD_V2_FLAG_HAS_GIT_SHA1.to_le_bytes());
    hdr[56..60].copy_from_slice(&raw_len.to_le_bytes());
    hdr[60..64].copy_from_slice(&stored_len.to_le_bytes());

    let mut crc = blaze_deflate::Crc32::new();
    crc.update(&hdr[0..64]);
    crc.update(payload);
    hdr[64..68].copy_from_slice(&crc.finish().to_le_bytes());

    let rec_len = hdr.len() + payload.len();
    let padded_rec_len = align8(rec_len);
    write(&hdr);
    write(payload);
    write(&[0; 7][..padded_rec_len - rec_len]);

    Ok(EncodedRecordV2 {
        id,
        offset,
        raw_len,
        stored_len,
        padded_len: padded_rec_len as u32,
    })
}

/// Decoded `BGOB` v2 / `BGWL` v1 record returned by [`read_record_v2_planted`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RecordV2<'b> {
    pub id: DualId,
    pub kind: ObjectKind,
    pub codec: SlabCodec,
    pub flags: u16,
    pub raw_len: u32,
    pub stored_len: u32,
    pub next_offset: usize,
    pub payload: SlabPayload<'b>,
}

/// Reads and CRC-verifies one `BGOB` v2 / `BGWL` v1 record starting at `offset` in `bytes`.
pub fn read_record_v2_planted<'b, P: Planted<GitEnginePlant>>(
    bytes: &'b [u8],
    offset: u64,
    max_bytes: usize,
    file_tag: GitFile,
    skip_crc_plant: GitEnginePlant,
    out: &mut cap::Vec<u8>,
    plant: P,
) -> Result<RecordV2<'b>, GitError> using alloc: Alloc<'_> {
    read_record(bytes, offset, max_bytes, file_tag, skip_crc_plant, plant, |decoded| {
        with alloc = alloc {
            out.clear();
            out.extend_from_slice(decoded);
        }
    })
}

fn read_record<'b, P: Planted<GitEnginePlant>>(
    bytes: &'b [u8],
    offset: u64,
    max_bytes: usize,
    file_tag: GitFile,
    skip_crc_plant: GitEnginePlant,
    plant: P,
    mut write: impl FnMut(&[u8]),
) -> Result<RecordV2<'b>, GitError> using alloc: Alloc<'_> {
    let off = usize::try_from(offset).map_err(|_| GitError {
        file: file_tag,
        at: offset,
        kind: ErrorKind::Malformed,
    })?;
    if off < SLAB_V2_HEADER_LEN || off + RECORD_V2_HEADER_LEN > bytes.len() {
        return Err(GitError { file: file_tag, at: offset, kind: ErrorKind::Malformed });
    }
    let hdr = &bytes[off..off + RECORD_V2_HEADER_LEN];
    let b3 = B3Id(hdr[0..32].try_into().expect("32 bytes"));
    let sha1 = Oid(hdr[32..52].try_into().expect("20 bytes"));
    let kind = kind_from_u8(hdr[52]).ok_or(GitError {
        file: file_tag,
        at: offset + 52,
        kind: ErrorKind::Malformed,
    })?;
    let codec = codec_from_u8(hdr[53]).ok_or(GitError {
        file: file_tag,
        at: offset + 53,
        kind: ErrorKind::Malformed,
    })?;
    let flags = u16_le(hdr, 54);
    let raw_len = u32_le(hdr, 56);
    let stored_len = u32_le(hdr, 60);
    let want_crc = u32_le(hdr, 64);

    if (raw_len as usize) > max_bytes {
        return Err(GitError { file: file_tag, at: offset + 56, kind: ErrorKind::BudgetExceeded });
    }
    let payload_start = off + RECORD_V2_HEADER_LEN;
    let payload_end = payload_start.checked_add(stored_len as usize).ok_or(GitError {
        file: file_tag,
        at: offset + 60,
        kind: ErrorKind::Malformed,
    })?;
    if payload_end > bytes.len() {
        return Err(GitError { file: file_tag, at: offset, kind: ErrorKind::Malformed });
    }
    let payload = &bytes[payload_start..payload_end];

    if !plant.has(skip_crc_plant) {
        let mut crc = blaze_deflate::Crc32::new();
        crc.update(&hdr[0..64]);
        crc.update(payload);
        if crc.finish() != want_crc {
            return Err(GitError {
                file: file_tag,
                at: offset + 64,
                kind: ErrorKind::ChecksumMismatch,
            });
        }
    }

    let next_offset = align8(payload_end);
    if next_offset > bytes.len() {
        return Err(GitError { file: file_tag, at: offset, kind: ErrorKind::Malformed });
    }

    match codec {
        SlabCodec::Raw => {
            if payload.len() != raw_len as usize {
                return Err(GitError { file: file_tag, at: offset, kind: ErrorKind::Malformed });
            }
            Ok(RecordV2 {
                id: DualId { b3, sha1 },
                kind,
                codec,
                flags,
                raw_len,
                stored_len,
                next_offset,
                payload: SlabPayload::Borrowed(payload),
            })
        }
        SlabCodec::Zstd => {
            let limits = ZstdLimits {
                most_output_bytes: max_bytes,
                most_window_bytes: 8 << 20,
                most_frames: 4,
            };
            let dec = decompress_in(payload, limits, alloc).map_err(|_| GitError {
                file: file_tag,
                at: offset,
                kind: ErrorKind::Compression,
            })?;
            if dec.len() != raw_len as usize {
                return Err(GitError { file: file_tag, at: offset, kind: ErrorKind::Malformed });
            }
            write(&dec);
            Ok(RecordV2 {
                id: DualId { b3, sha1 },
                kind,
                codec,
                flags,
                raw_len,
                stored_len,
                next_offset,
                payload: SlabPayload::InOut,
            })
        }
    }
}

/// Append-only encoder for a `BGOB` v2 dual-hash object slab.
pub struct SlabV2Writer<'a> {
    slab_id: u16,
    compression: SlabCompression,
    buf: Guarded<'a, cap::Vec<u8>>,
    entries: Scratch<'a, DualIndexEntry>,
    raw_bytes_total: u64,
    stored_bytes_total: u64,
}

impl<'a> SlabV2Writer<'a> {
    pub fn new(slab_id: u16, compression: SlabCompression) -> SlabV2Writer<'a>
    using alloc: Alloc<'a> {
        let mut buf = guard(cap::Vec::with_capacity(SLAB_V2_HEADER_LEN), alloc);
        write_slab_v2_header(&mut buf.0);
        SlabV2Writer {
            slab_id,
            compression,
            buf,
            entries: Scratch::new(),
            raw_bytes_total: 0,
            stored_bytes_total: 0,
        }
    }

    pub fn append(
        &mut self,
        id: DualId,
        kind: ObjectKind,
        body: &[u8],
    ) -> Result<DualIndexEntry, GitError> {
        with alloc = self.buf.1 {
            let rec =
                encode_record_v2(id, kind, body, self.compression, GitFile::Slab, &mut self.buf.0)?;
            self.raw_bytes_total = self.raw_bytes_total.saturating_add(u64::from(rec.raw_len));
            self.stored_bytes_total = self.stored_bytes_total.saturating_add(u64::from(rec.stored_len));
            let entry = DualIndexEntry {
                id,
                slab_id: self.slab_id,
                offset: rec.offset,
                raw_len: rec.raw_len,
            };
            self.entries.push(entry);
            Ok(entry)
        }
    }

    /// Appends raw pre-encoded 8-byte-aligned `BGOB` v2 record bytes copied directly from a
    /// verified `BGWL` v1 WAL (zero recompression, zero re-hashing!).
    pub fn append_preencoded_record(
        &mut self,
        id: DualId,
        raw_len: u32,
        record_bytes_aligned: &[u8],
    ) -> Result<DualIndexEntry, GitError> {
        let offset = self.buf.0.len() as u64;
        if offset >= (1u64 << 48) {
            return Err(GitError { file: GitFile::Slab, at: offset, kind: ErrorKind::BudgetExceeded });
        }
        let entry = DualIndexEntry { id, slab_id: self.slab_id, offset, raw_len };
        with alloc = self.buf.1 {
            self.buf.0.extend_from_slice(record_bytes_aligned);
            self.entries.push(entry);
        }
        self.raw_bytes_total = self.raw_bytes_total.saturating_add(u64::from(raw_len));
        self.stored_bytes_total =
            self.stored_bytes_total.saturating_add(record_bytes_aligned.len() as u64);
        Ok(entry)
    }

    pub fn bytes(&self) -> &[u8] {
        &self.buf.0
    }

    pub fn entries(&self) -> &[DualIndexEntry] {
        &self.entries
    }

    pub fn into_parts(self) -> (Guarded<'a, cap::Vec<u8>>, Guarded<'a, cap::Vec<DualIndexEntry>>) {
        (self.buf, self.entries.into_inner())
    }
}

/// Zero-copy reader over a mapped `BGOB` v2 slab.
#[derive(Clone, Copy)]
pub struct SlabV2Reader<'b> {
    bytes: &'b [u8],
}

impl<'b> SlabV2Reader<'b> {
    pub fn parse(bytes: &'b [u8]) -> Result<SlabV2Reader<'b>, GitError> {
        if bytes.len() < SLAB_V2_HEADER_LEN || &bytes[0..4] != BGOB_MAGIC {
            return Err(GitError { file: GitFile::Slab, at: 0, kind: ErrorKind::Malformed });
        }
        let version = u32_le(bytes, 4);
        if version != 2 {
            return Err(GitError {
                file: GitFile::Slab,
                at: 4,
                kind: ErrorKind::UnsupportedVersion(version),
            });
        }
        Ok(SlabV2Reader { bytes })
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.bytes.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.bytes.len() <= SLAB_V2_HEADER_LEN
    }

    pub fn read_at<'a>(
        &self,
        offset: u64,
        max_bytes: usize,
        alloc: Alloc<'a>,
        out: &mut AVec<'a, u8>,
    ) -> Result<RecordV2<'b>, GitError> {
        with alloc = alloc {
            read_record(
                self.bytes,
                offset,
                max_bytes,
                GitFile::Slab,
                GitEnginePlant::SkipSlabCrcCheck,
                NoPlant,
                |decoded| {
                    out.clear();
                    out.extend_from_slice(decoded);
                },
            )
        }
    }

    pub fn read_at_planted<P: Planted<GitEnginePlant>>(
        &self,
        offset: u64,
        max_bytes: usize,
        out: &mut cap::Vec<u8>,
        plant: P,
    ) -> Result<RecordV2<'b>, GitError> using alloc: Alloc<'_> {
        read_record_v2_planted(
            self.bytes,
            offset,
            max_bytes,
            GitFile::Slab,
            GitEnginePlant::SkipSlabCrcCheck,
            out,
            plant,
        )
    }

    /// Scans all record headers in this `BGOB` v2 slab into `out`.
    pub fn scan_headers(
        &self,
        slab_id: u16,
        out: &mut cap::Vec<DualIndexEntry>,
    ) -> Result<(), GitError> using alloc: Alloc<'_> {
        let mut pos = SLAB_V2_HEADER_LEN;
        while pos < self.bytes.len() {
            if pos + RECORD_V2_HEADER_LEN > self.bytes.len() {
                return Err(GitError {
                    file: GitFile::Slab,
                    at: pos as u64,
                    kind: ErrorKind::Malformed,
                });
            }
            let hdr = &self.bytes[pos..pos + RECORD_V2_HEADER_LEN];
            let b3 = B3Id(hdr[0..32].try_into().expect("32 bytes"));
            let sha1 = Oid(hdr[32..52].try_into().expect("20 bytes"));
            let _kind = kind_from_u8(hdr[52]).ok_or(GitError {
                file: GitFile::Slab,
                at: (pos + 52) as u64,
                kind: ErrorKind::Malformed,
            })?;
            let raw_len = u32_le(hdr, 56);
            let stored_len = u32_le(hdr, 60) as usize;
            let end = pos
                .checked_add(RECORD_V2_HEADER_LEN)
                .and_then(|v| v.checked_add(stored_len))
                .ok_or(GitError {
                    file: GitFile::Slab,
                    at: pos as u64,
                    kind: ErrorKind::Malformed,
                })?;
            let next = align8(end);
            if next > self.bytes.len() {
                return Err(GitError {
                    file: GitFile::Slab,
                    at: pos as u64,
                    kind: ErrorKind::Malformed,
                });
            }
            out.push(DualIndexEntry {
                id: DualId { b3, sha1 },
                slab_id,
                offset: pos as u64,
                raw_len,
            });
            pos = next;
        }
        Ok(())
    }
}

// ---------------------------------------------------------------------------
// `BGIX` v2 Dual-Key Mmap Index (`B3Id` + `Oid` -> dense row)
// ---------------------------------------------------------------------------

const BGIX_V2_HEADER_LEN: usize = 16;
const BGIX_V2_FANOUT_LEN: usize = 256 * 4;
const BGIX_V2_ROW_LEN: usize = 64;

/// One row decoded from a [`DualIndex`] (`BGIX` v2).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct DualIndexRow {
    pub id: DualId,
    pub slab_id: u16,
    pub offset: u64,
    pub raw_len: u32,
}

/// Proof token returned once when a `BGIX` v2 buffer passes header + dual-fanout verification
/// (rule `verify-once`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct VerifiedDualIndex {
    len: usize,
    count: u32,
    trailer_crc: u32,
}

impl VerifiedDualIndex {
    #[inline]
    pub const fn trailer_crc(self) -> u32 {
        self.trailer_crc
    }

    #[inline]
    pub const fn count(self) -> u32 {
        self.count
    }
}

/// Encodes a `BGIX` v2 dual-key binary index from `entries` (deduplicating by `B3Id`).
pub fn encode_dual_index(
    entries: &[DualIndexEntry],
    out: &mut cap::Vec<u8>,
) -> Result<u32, GitError> using alloc: Alloc<'_> {
    out.clear();
    let mut by_b3 = Scratch::with_capacity(entries.len());
    by_b3.extend_from_slice(entries);
    by_b3.sort_unstable_by(|a, b| a.id.b3.cmp(&b.id.b3));

    let mut unique: Scratch<'_, DualIndexEntry> = Scratch::with_capacity(by_b3.len());
    for e in by_b3.iter().copied() {
        if unique.last().is_some_and(|prev| prev.id.b3 == e.id.b3) {
            continue;
        }
        unique.push(e);
    }

    let count = u32::try_from(unique.len()).map_err(|_| GitError {
        file: GitFile::SlabIndex,
        at: 0,
        kind: ErrorKind::BudgetExceeded,
    })?;
    let n = unique.len();

    // Sort row indices by SHA-1 for the second fanout + binary-search table.
    let mut sha1_order = Scratch::with_capacity(n);
    for i in 0..n {
        sha1_order.push(i as u32);
    }
    sha1_order.sort_unstable_by(|&a, &b| unique[a as usize].id.sha1.cmp(&unique[b as usize].id.sha1));

    let total_bytes = BGIX_V2_HEADER_LEN + 2 * BGIX_V2_FANOUT_LEN + n * (32 + 4 + 20 + 4 + 64) + 4;
    out.reserve(total_bytes);

    // Header (16B).
    out.extend_from_slice(BGIX_MAGIC);
    out.extend_from_slice(&2u32.to_le_bytes());
    out.extend_from_slice(&count.to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());

    // 1. B3Id 256-entry BE fanout + sorted keys + row indices (identity `0..N` since rows are B3-sorted!).
    let mut running = 0u32;
    let mut idx = 0usize;
    for byte in 0..256usize {
        while idx < n && usize::from(unique[idx].id.b3.0[0]) <= byte {
            running += 1;
            idx += 1;
        }
        out.extend_from_slice(&running.to_be_bytes());
    }
    for e in unique.iter() {
        out.extend_from_slice(&e.id.b3.0);
    }
    for row_idx in 0..n {
        out.extend_from_slice(&(row_idx as u32).to_le_bytes());
    }

    // 2. SHA-1 256-entry BE fanout + sorted keys + row indices.
    let mut running_s = 0u32;
    let mut idx_s = 0usize;
    for byte in 0..256usize {
        while idx_s < n && usize::from(unique[sha1_order[idx_s] as usize].id.sha1.0[0]) <= byte {
            running_s += 1;
            idx_s += 1;
        }
        out.extend_from_slice(&running_s.to_be_bytes());
    }
    for &row_idx in sha1_order.iter() {
        out.extend_from_slice(&unique[row_idx as usize].id.sha1.0);
    }
    for &row_idx in sha1_order.iter() {
        out.extend_from_slice(&row_idx.to_le_bytes());
    }

    // 3. Dense 64-byte rows table: b3[32] | sha1[20] | packed_loc(u64 LE) | raw_len(u32 LE).
    for e in unique.iter() {
        out.extend_from_slice(&e.id.b3.0);
        out.extend_from_slice(&e.id.sha1.0);
        let packed = (u64::from(e.slab_id) << 48) | (e.offset & 0x0000_FFFF_FFFF_FFFF);
        out.extend_from_slice(&packed.to_le_bytes());
        out.extend_from_slice(&e.raw_len.to_le_bytes());
    }

    let trailer = crc32(out);
    out.extend_from_slice(&trailer.to_le_bytes());
    Ok(count)
}

/// Zero-copy `BGIX` v2 dual-key mmap index reader.
#[derive(Clone, Copy)]
pub struct DualIndex<'b> {
    bytes: &'b [u8],
    count: u32,
}

impl<'b> DualIndex<'b> {
    /// Parses a mapped `BGIX` v2 file in O(1), touching only the header and both 1 KiB fanouts.
    pub fn parse_header_fast(bytes: &'b [u8], max_entries: u32) -> Result<DualIndex<'b>, GitError> {
        let min_len = BGIX_V2_HEADER_LEN + 2 * BGIX_V2_FANOUT_LEN + 4;
        if bytes.len() < min_len || &bytes[0..4] != BGIX_MAGIC {
            return Err(GitError { file: GitFile::SlabIndex, at: 0, kind: ErrorKind::Malformed });
        }
        let version = u32_le(bytes, 4);
        if version != 2 {
            return Err(GitError {
                file: GitFile::SlabIndex,
                at: 4,
                kind: ErrorKind::UnsupportedVersion(version),
            });
        }
        let count = u32_le(bytes, 8);
        if count > max_entries {
            return Err(GitError {
                file: GitFile::SlabIndex,
                at: 8,
                kind: ErrorKind::TooManyEntries { count, most: max_entries },
            });
        }
        let n = count as usize;
        let expected = min_len
            .checked_add(n.checked_mul(124).ok_or(GitError {
                file: GitFile::SlabIndex,
                at: 8,
                kind: ErrorKind::Malformed,
            })?)
            .ok_or(GitError { file: GitFile::SlabIndex, at: 8, kind: ErrorKind::Malformed })?;
        if bytes.len() != expected {
            return Err(GitError { file: GitFile::SlabIndex, at: 0, kind: ErrorKind::Malformed });
        }

        let b3_fanout_off = BGIX_V2_HEADER_LEN;
        verify_fanout(bytes, b3_fanout_off, count)?;

        let sha1_fanout_off = b3_fanout_off + BGIX_V2_FANOUT_LEN + n * 36;
        verify_fanout(bytes, sha1_fanout_off, count)?;

        Ok(DualIndex { bytes, count })
    }

    /// Parses and CRC-32-verifies the entire `BGIX` v2 buffer.
    pub fn parse(bytes: &'b [u8], max_entries: u32) -> Result<DualIndex<'b>, GitError> {
        let idx = DualIndex::parse_header_fast(bytes, max_entries)?;
        let body_end = bytes.len() - 4;
        let want_crc = u32_le(bytes, body_end);
        if crc32(&bytes[..body_end]) != want_crc {
            return Err(GitError {
                file: GitFile::SlabIndex,
                at: body_end as u64,
                kind: ErrorKind::ChecksumMismatch,
            });
        }
        Ok(idx)
    }

    #[inline]
    pub fn proof(&self) -> VerifiedDualIndex {
        let trailer_crc = u32_le(self.bytes, self.bytes.len() - 4);
        VerifiedDualIndex { len: self.bytes.len(), count: self.count, trailer_crc }
    }

    #[inline]
    pub fn from_verified(bytes: &'b [u8], proof: VerifiedDualIndex) -> Result<DualIndex<'b>, GitError> {
        if bytes.len() != proof.len {
            return Err(GitError { file: GitFile::SlabIndex, at: 0, kind: ErrorKind::Malformed });
        }
        Ok(DualIndex { bytes, count: proof.count })
    }

    #[inline]
    pub const fn len(&self) -> u32 {
        self.count
    }

    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.count == 0
    }

    #[inline]
    pub fn trailer_crc(&self) -> u32 {
        u32_le(self.bytes, self.bytes.len() - 4)
    }

    #[inline]
    fn b3_keys_off(&self) -> usize {
        BGIX_V2_HEADER_LEN + BGIX_V2_FANOUT_LEN
    }

    #[inline]
    fn b3_rows_off(&self) -> usize {
        self.b3_keys_off() + (self.count as usize) * 32
    }

    #[inline]
    fn sha1_fanout_off(&self) -> usize {
        self.b3_rows_off() + (self.count as usize) * 4
    }

    #[inline]
    fn sha1_keys_off(&self) -> usize {
        self.sha1_fanout_off() + BGIX_V2_FANOUT_LEN
    }

    #[inline]
    fn sha1_rows_off(&self) -> usize {
        self.sha1_keys_off() + (self.count as usize) * 20
    }

    #[inline]
    fn rows_table_off(&self) -> usize {
        self.sha1_rows_off() + (self.count as usize) * 4
    }

    #[inline]
    pub fn row(&self, row_idx: u32) -> DualIndexRow {
        let off = self.rows_table_off() + (row_idx as usize) * BGIX_V2_ROW_LEN;
        let b3 = B3Id(self.bytes[off..off + 32].try_into().expect("32 bytes"));
        let sha1 = Oid(self.bytes[off + 32..off + 52].try_into().expect("20 bytes"));
        let packed = u64_le(self.bytes, off + 52);
        let raw_len = u32_le(self.bytes, off + 60);
        DualIndexRow {
            id: DualId { b3, sha1 },
            slab_id: (packed >> 48) as u16,
            offset: packed & 0x0000_FFFF_FFFF_FFFF,
            raw_len,
        }
    }

    /// O(log N) lookup by native BLAKE3 [`B3Id`] with zero allocations.
    pub fn lookup_b3(&self, id: &B3Id) -> Option<DualIndexRow> {
        let first = usize::from(id.0[0]);
        let mut lo = if first == 0 { 0 } else { u32_be(self.bytes, BGIX_V2_HEADER_LEN + (first - 1) * 4) };
        let mut hi = u32_be(self.bytes, BGIX_V2_HEADER_LEN + first * 4);
        let keys_off = self.b3_keys_off();
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let start = keys_off + (mid as usize) * 32;
            match self.bytes[start..start + 32].cmp(&id.0[..]) {
                Ordering::Less => lo = mid + 1,
                Ordering::Greater => hi = mid,
                Ordering::Equal => {
                    let row_idx = u32_le(self.bytes, self.b3_rows_off() + (mid as usize) * 4);
                    return Some(self.row(row_idx));
                }
            }
        }
        None
    }

    /// O(log N) lookup by Git SHA-1 [`Oid`] with zero allocations.
    pub fn lookup_sha1(&self, oid: &Oid) -> Option<DualIndexRow> {
        let first = usize::from(oid.0[0]);
        let fanout_off = self.sha1_fanout_off();
        let mut lo = if first == 0 { 0 } else { u32_be(self.bytes, fanout_off + (first - 1) * 4) };
        let mut hi = u32_be(self.bytes, fanout_off + first * 4);
        let keys_off = self.sha1_keys_off();
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let start = keys_off + (mid as usize) * 20;
            match self.bytes[start..start + 20].cmp(&oid.0[..]) {
                Ordering::Less => lo = mid + 1,
                Ordering::Greater => hi = mid,
                Ordering::Equal => {
                    let row_idx = u32_le(self.bytes, self.sha1_rows_off() + (mid as usize) * 4);
                    return Some(self.row(row_idx));
                }
            }
        }
        None
    }
}

fn verify_fanout(bytes: &[u8], fanout_off: usize, count: u32) -> Result<(), GitError> {
    let mut prev = 0u32;
    for b in 0..256usize {
        let cur = u32_be(bytes, fanout_off + b * 4);
        if cur < prev || cur > count {
            return Err(GitError {
                file: GitFile::SlabIndex,
                at: (fanout_off + b * 4) as u64,
                kind: ErrorKind::Malformed,
            });
        }
        prev = cur;
    }
    if prev != count {
        return Err(GitError {
            file: GitFile::SlabIndex,
            at: (fanout_off + 255 * 4) as u64,
            kind: ErrorKind::Malformed,
        });
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// `BGWL` v1 Append-Only Write-Ahead Log (`objects/wal.bgwl`)
// ---------------------------------------------------------------------------

/// Writes the 16-byte `BGWL` v1 WAL header into `out`.
pub fn write_wal_header<'a>(base_index_crc: u32, out: &mut AVec<'a, u8>) {
    out.extend_from_slice(&wal_header(base_index_crc));
}

pub(crate) fn wal_header(base_index_crc: u32) -> [u8; WAL_HEADER_LEN] {
    let mut header = [0; WAL_HEADER_LEN];
    header[..4].copy_from_slice(BGWL_MAGIC);
    header[4..8].copy_from_slice(&1u32.to_le_bytes());
    header[8..12].copy_from_slice(&base_index_crc.to_le_bytes());
    header
}

/// Appends one `BGOB` v2 record to a `BGWL` v1 WAL byte buffer.
pub fn append_wal_record<'a>(
    id: DualId,
    kind: ObjectKind,
    body: &[u8],
    compression: SlabCompression,
    alloc: Alloc<'a>,
    wal_buf: &mut AVec<'a, u8>,
) -> Result<EncodedRecordV2, GitError> {
    let offset = wal_buf.len() as u64;
    with alloc = alloc {
        encode_record(id, kind, body, compression, GitFile::Wal, offset, |bytes| {
            wal_buf.extend_from_slice(bytes);
        })
    }
}

/// One scanned valid record location inside a `BGWL` v1 WAL.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct WalEntry {
    pub id: DualId,
    pub kind: ObjectKind,
    pub offset: u64,
    pub raw_len: u32,
    pub record_len: u32,
}

/// Zero-copy reader over a `BGWL` v1 write-ahead log bounded by `wal_valid_len`.
#[derive(Clone, Copy)]
pub struct WalReader<'b> {
    bytes: &'b [u8],
    base_index_crc: u32,
}

impl<'b> WalReader<'b> {
    /// Opens the committed prefix `bytes[..wal_valid_len]` of a `BGWL` v1 file.
    ///
    /// Any torn/unsynced bytes past `wal_valid_len` are ignored. Fails loudly if `wal_valid_len`
    /// exceeds the actual file size (truncated WAL past committed superblock!) or the header is
    /// invalid.
    pub fn parse(bytes: &'b [u8], wal_valid_len: u64) -> Result<WalReader<'b>, GitError> {
        let valid_len = usize::try_from(wal_valid_len).map_err(|_| GitError {
            file: GitFile::Wal,
            at: wal_valid_len,
            kind: ErrorKind::Malformed,
        })?;
        if valid_len < WAL_HEADER_LEN || valid_len > bytes.len() {
            return Err(GitError {
                file: GitFile::Wal,
                at: wal_valid_len,
                kind: ErrorKind::Malformed,
            });
        }
        let slice = &bytes[..valid_len];
        if &slice[0..4] != BGWL_MAGIC {
            return Err(GitError { file: GitFile::Wal, at: 0, kind: ErrorKind::Malformed });
        }
        let version = u32_le(slice, 4);
        if version != 1 {
            return Err(GitError {
                file: GitFile::Wal,
                at: 4,
                kind: ErrorKind::UnsupportedVersion(version),
            });
        }
        let base_index_crc = u32_le(slice, 8);
        Ok(WalReader { bytes: slice, base_index_crc })
    }

    #[inline]
    pub const fn base_index_crc(&self) -> u32 {
        self.base_index_crc
    }

    #[inline]
    pub const fn valid_len(&self) -> u64 {
        self.bytes.len() as u64
    }

    #[inline]
    pub const fn committed_bytes(&self) -> &'b [u8] {
        self.bytes
    }

    /// Reads the record at `offset` with full CRC-32 verification (`NoPlant`).
    pub fn read_at<'a>(
        &self,
        offset: u64,
        max_bytes: usize,
        alloc: Alloc<'a>,
        out: &mut AVec<'a, u8>,
    ) -> Result<RecordV2<'b>, GitError> {
        self.read_at_planted(offset, max_bytes, alloc, out, NoPlant)
    }

    /// Reads the record at `offset` with an optional planted-bug control (`SkipWalCrcCheck`).
    pub fn read_at_planted<'a, P: Planted<GitEnginePlant>>(
        &self,
        offset: u64,
        max_bytes: usize,
        alloc: Alloc<'a>,
        out: &mut AVec<'a, u8>,
        plant: P,
    ) -> Result<RecordV2<'b>, GitError> {
        with alloc = alloc {
            read_record(
                self.bytes,
                offset,
                max_bytes,
                GitFile::Wal,
                GitEnginePlant::SkipWalCrcCheck,
                plant,
                |decoded| {
                    out.clear();
                    out.extend_from_slice(decoded);
                },
            )
        }
    }

    /// Scans and verifies every committed record in `WAL_HEADER_LEN..valid_len` (`NoPlant`).
    pub fn scan_records<'a>(&self, out: &mut AVec<'a, WalEntry>) -> Result<(), GitError> {
        self.visit_records(NoPlant, |entry| out.push(entry))
    }

    /// Scans and verifies every committed record in `WAL_HEADER_LEN..valid_len`, allowing a
    /// planted-bug control (`SkipWalCrcCheck`) in DST oracle controls.
    pub fn scan_records_planted<P: Planted<GitEnginePlant>>(
        &self,
        out: &mut cap::Vec<WalEntry>,
        plant: P,
    ) -> Result<(), GitError> using alloc: Alloc<'_> {
        self.visit_records(plant, |entry| {
            with alloc = alloc {
                out.push(entry);
            }
        })
    }

    fn visit_records<P: Planted<GitEnginePlant>>(
        &self,
        plant: P,
        mut visit: impl FnMut(WalEntry),
    ) -> Result<(), GitError> {
        let mut pos = WAL_HEADER_LEN;
        while pos < self.bytes.len() {
            if pos + RECORD_V2_HEADER_LEN > self.bytes.len() {
                return Err(GitError {
                    file: GitFile::Wal,
                    at: pos as u64,
                    kind: ErrorKind::Malformed,
                });
            }
            let hdr = &self.bytes[pos..pos + RECORD_V2_HEADER_LEN];
            let b3 = B3Id(hdr[0..32].try_into().expect("32 bytes"));
            let sha1 = Oid(hdr[32..52].try_into().expect("20 bytes"));
            let kind = kind_from_u8(hdr[52]).ok_or(GitError {
                file: GitFile::Wal,
                at: (pos + 52) as u64,
                kind: ErrorKind::Malformed,
            })?;
            let _codec = codec_from_u8(hdr[53]).ok_or(GitError {
                file: GitFile::Wal,
                at: (pos + 53) as u64,
                kind: ErrorKind::Malformed,
            })?;
            let raw_len = u32_le(hdr, 56);
            let stored_len = u32_le(hdr, 60) as usize;
            let want_crc = u32_le(hdr, 64);

            let payload_start = pos + RECORD_V2_HEADER_LEN;
            let payload_end = payload_start.checked_add(stored_len).ok_or(GitError {
                file: GitFile::Wal,
                at: (pos + 60) as u64,
                kind: ErrorKind::Malformed,
            })?;
            let next = align8(payload_end);
            if next > self.bytes.len() {
                return Err(GitError {
                    file: GitFile::Wal,
                    at: pos as u64,
                    kind: ErrorKind::Malformed,
                });
            }
            if !plant.has(GitEnginePlant::SkipWalCrcCheck) {
                let mut crc = blaze_deflate::Crc32::new();
                crc.update(&hdr[0..64]);
                crc.update(&self.bytes[payload_start..payload_end]);
                if crc.finish() != want_crc {
                    return Err(GitError {
                        file: GitFile::Wal,
                        at: (pos + 64) as u64,
                        kind: ErrorKind::ChecksumMismatch,
                    });
                }
            }
            visit(WalEntry {
                id: DualId { b3, sha1 },
                kind,
                offset: pos as u64,
                raw_len,
                record_len: (next - pos) as u32,
            });
            pos = next;
        }
        Ok(())
    }
}

/// Output of pure sans-IO WAL compaction ([`compact_wal_to_slab_v2`]).
pub struct CompactedWal<'a> {
    pub new_slab_id: u16,
    pub slab_bytes: AVec<'a, u8>,
    pub index_bytes: AVec<'a, u8>,
    pub fresh_wal_bytes: AVec<'a, u8>,
    pub objects_compacted: u32,
    pub total_indexed: u32,
}

/// Pure sans-IO compaction of all committed `BGWL` v1 WAL records into a new immutable `BGOB` v2
/// slab (`new_slab_id`) + merged `BGIX` v2 dual-key index + fresh empty `BGWL` v1 WAL header.
///
/// Copies verified aligned records directly from WAL bytes without recompressing or re-hashing!
pub fn compact_wal_to_slab_v2<'a>(
    existing_index: Option<DualIndex<'_>>,
    wal: WalReader<'_>,
    new_slab_id: u16,
    alloc: Alloc<'a>,
) -> Result<CompactedWal<'a>, GitError> {
    with alloc = alloc {
        compact_wal(existing_index, wal, new_slab_id)
    }
}

fn compact_wal<'a>(
    existing_index: Option<DualIndex<'_>>,
    wal: WalReader<'_>,
    new_slab_id: u16,
) -> Result<CompactedWal<'a>, GitError> using alloc: Alloc<'a> {
    let mut wal_entries = Scratch::new();
    wal.scan_records_planted(&mut wal_entries, NoPlant)?;

    let mut slab_writer = SlabV2Writer::new(new_slab_id, SlabCompression::RawOnly);
    let mut all_entries = Scratch::new();

    if let Some(idx) = existing_index {
        all_entries.reserve(idx.len() as usize + wal_entries.len());
        for i in 0..idx.len() {
            let row = idx.row(i);
            all_entries.push(DualIndexEntry {
                id: row.id,
                slab_id: row.slab_id,
                offset: row.offset,
                raw_len: row.raw_len,
            });
        }
    }

    let wal_bytes = wal.committed_bytes();
    let mut objects_compacted = 0u32;
    for e in wal_entries.iter() {
        if existing_index.is_some_and(|idx| idx.lookup_b3(&e.id.b3).is_some()) {
            continue;
        }
        let start = e.offset as usize;
        let end = start + (e.record_len as usize);
        let idx_entry = slab_writer.append_preencoded_record(e.id, e.raw_len, &wal_bytes[start..end])?;
        all_entries.push(idx_entry);
        objects_compacted += 1;
    }

    let slab_bytes = Vec::from_slice_in(slab_writer.bytes(), alloc);
    drop(slab_writer);
    let mut index_bytes = Scratch::new();
    let total_indexed = encode_dual_index(&all_entries, &mut index_bytes)?;
    let new_index_crc = u32_le(&index_bytes, index_bytes.len() - 4);
    let mut fresh_wal_bytes = Vec::with_capacity_in(WAL_HEADER_LEN, alloc);
    write_wal_header(new_index_crc, &mut fresh_wal_bytes);

    Ok(CompactedWal {
        new_slab_id,
        slab_bytes,
        index_bytes: Vec::from_slice_in(&index_bytes, alloc),
        fresh_wal_bytes,
        objects_compacted,
        total_indexed,
    })
}

// ---------------------------------------------------------------------------
// `BGWS` v1 Atomic Workspace Superblock (`vfs.bgws`)
// ---------------------------------------------------------------------------

/// Owned `BGWS` v1 workspace superblock (all root hashes + committed WAL watermark).
#[derive(PartialEq, Eq, Debug)]
pub struct WorkspaceSuperblock<'a> {
    pub generation: u64,
    pub wal_valid_len: u64,
    pub head_commit: DualId,
    pub head_tree: DualId,
    pub index_tree: DualId,
    pub work_tree: DualId,
    pub head_ref: AString<'a>,
    pub flags: u16,
}

impl<'a> WorkspaceSuperblock<'a> {
    /// Creates an initial empty workspace superblock on branch `head_ref` (e.g. `"refs/heads/main"`).
    pub fn empty(head_ref: &str, wal_valid_len: u64, alloc: Alloc<'a>) -> WorkspaceSuperblock<'a> {
        let empty = empty_tree_dual();
        let flags = if head_ref.is_empty() { BGWS_FLAG_DETACHED } else { 0 };
        WorkspaceSuperblock {
            generation: 0,
            wal_valid_len,
            head_commit: DualId::ZERO,
            head_tree: empty,
            index_tree: empty,
            work_tree: empty,
            head_ref: String::from_str_in(head_ref, alloc),
            flags,
        }
    }

    pub fn clone_in<'b>(&self, alloc: Alloc<'b>) -> WorkspaceSuperblock<'b> {
        WorkspaceSuperblock {
            generation: self.generation,
            wal_valid_len: self.wal_valid_len,
            head_commit: self.head_commit,
            head_tree: self.head_tree,
            index_tree: self.index_tree,
            work_tree: self.work_tree,
            head_ref: String::from_str_in(self.head_ref.as_str(), alloc),
            flags: self.flags,
        }
    }

    /// Encodes this superblock with its trailing CRC-32 into `out` (cleared first).
    pub fn encode(&self, out: &mut AVec<'a, u8>) -> Result<(), GitError> {
        let ref_bytes = self.head_ref.as_str().as_bytes();
        let ref_len = u16::try_from(ref_bytes.len()).map_err(|_| GitError {
            file: GitFile::WorkspaceSuperblock,
            at: 0,
            kind: ErrorKind::BudgetExceeded,
        })?;
        out.clear();
        out.reserve(BGWS_FIXED_LEN + ref_bytes.len() + 4);
        out.extend_from_slice(BGWS_MAGIC);
        out.extend_from_slice(&1u32.to_le_bytes());
        out.extend_from_slice(&self.generation.to_le_bytes());
        out.extend_from_slice(&self.wal_valid_len.to_le_bytes());
        out.extend_from_slice(&self.head_commit.b3.0);
        out.extend_from_slice(&self.head_commit.sha1.0);
        out.extend_from_slice(&self.head_tree.b3.0);
        out.extend_from_slice(&self.head_tree.sha1.0);
        out.extend_from_slice(&self.index_tree.b3.0);
        out.extend_from_slice(&self.index_tree.sha1.0);
        out.extend_from_slice(&self.work_tree.b3.0);
        out.extend_from_slice(&self.work_tree.sha1.0);
        out.extend_from_slice(&ref_len.to_le_bytes());
        out.extend_from_slice(&self.flags.to_le_bytes());
        out.extend_from_slice(ref_bytes);
        let crc = crc32(out);
        out.extend_from_slice(&crc.to_le_bytes());
        Ok(())
    }

    /// Decodes and CRC-32-verifies a `BGWS` v1 superblock.
    pub fn decode(bytes: &[u8], alloc: Alloc<'a>) -> Result<WorkspaceSuperblock<'a>, GitError> {
        let view = WorkspaceSuperblockView::parse(bytes)?;
        Ok(WorkspaceSuperblock {
            generation: view.generation(),
            wal_valid_len: view.wal_valid_len(),
            head_commit: view.head_commit(),
            head_tree: view.head_tree(),
            index_tree: view.index_tree(),
            work_tree: view.work_tree(),
            head_ref: String::from_str_in(view.head_ref(), alloc),
            flags: view.flags(),
        })
    }
}

/// Zero-copy, zero-alloc view over a verified `BGWS` v1 superblock buffer (for O(1) `blaze check`
/// pread certificate fast-path!).
#[derive(Clone, Copy, Debug)]
pub struct WorkspaceSuperblockView<'b> {
    bytes: &'b [u8],
    ref_len: usize,
}

impl<'b> WorkspaceSuperblockView<'b> {
    pub fn parse(bytes: &'b [u8]) -> Result<WorkspaceSuperblockView<'b>, GitError> {
        if bytes.len() < BGWS_FIXED_LEN + 4 || &bytes[0..4] != BGWS_MAGIC {
            return Err(GitError {
                file: GitFile::WorkspaceSuperblock,
                at: 0,
                kind: ErrorKind::Malformed,
            });
        }
        let version = u32_le(bytes, 4);
        if version != 1 {
            return Err(GitError {
                file: GitFile::WorkspaceSuperblock,
                at: 4,
                kind: ErrorKind::UnsupportedVersion(version),
            });
        }
        let ref_len = usize::from(u16_le(bytes, 232));
        let expected_len = BGWS_FIXED_LEN + ref_len + 4;
        if bytes.len() != expected_len {
            return Err(GitError {
                file: GitFile::WorkspaceSuperblock,
                at: 232,
                kind: ErrorKind::Malformed,
            });
        }
        let body_end = BGWS_FIXED_LEN + ref_len;
        let want_crc = u32_le(bytes, body_end);
        if crc32(&bytes[..body_end]) != want_crc {
            return Err(GitError {
                file: GitFile::WorkspaceSuperblock,
                at: body_end as u64,
                kind: ErrorKind::ChecksumMismatch,
            });
        }
        let _ = core::str::from_utf8(&bytes[BGWS_FIXED_LEN..body_end]).map_err(|_| GitError {
            file: GitFile::WorkspaceSuperblock,
            at: BGWS_FIXED_LEN as u64,
            kind: ErrorKind::Malformed,
        })?;
        Ok(WorkspaceSuperblockView { bytes, ref_len })
    }

    #[inline]
    pub fn generation(&self) -> u64 {
        u64_le(self.bytes, 8)
    }

    #[inline]
    pub fn wal_valid_len(&self) -> u64 {
        u64_le(self.bytes, 16)
    }

    #[inline]
    pub fn head_commit(&self) -> DualId {
        DualId {
            b3: B3Id(self.bytes[24..56].try_into().expect("32 bytes")),
            sha1: Oid(self.bytes[56..76].try_into().expect("20 bytes")),
        }
    }

    #[inline]
    pub fn head_tree(&self) -> DualId {
        DualId {
            b3: B3Id(self.bytes[76..108].try_into().expect("32 bytes")),
            sha1: Oid(self.bytes[108..128].try_into().expect("20 bytes")),
        }
    }

    #[inline]
    pub fn index_tree(&self) -> DualId {
        DualId {
            b3: B3Id(self.bytes[128..160].try_into().expect("32 bytes")),
            sha1: Oid(self.bytes[160..180].try_into().expect("20 bytes")),
        }
    }

    #[inline]
    pub fn work_tree(&self) -> DualId {
        DualId {
            b3: B3Id(self.bytes[180..212].try_into().expect("32 bytes")),
            sha1: Oid(self.bytes[212..232].try_into().expect("20 bytes")),
        }
    }

    #[inline]
    pub fn flags(&self) -> u16 {
        u16_le(self.bytes, 234)
    }

    #[inline]
    pub fn head_ref(&self) -> &'b str {
        core::str::from_utf8(&self.bytes[BGWS_FIXED_LEN..BGWS_FIXED_LEN + self.ref_len])
            .expect("validated utf8")
    }
}
