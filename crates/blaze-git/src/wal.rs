//! Dual-key `.bgit` persistence codecs: `BGOB` v2 object slabs, `BGIX` v2 dual-key mmap index
//! (`B3Id` + `Oid`), `BGWL` v1 append-only write-ahead log (with bounded crash truncation &
//! compaction), and `BGWS` v1 atomic workspace superblock.
//!
//! Pure `#![no_std]` sans-IO binary encoders and zero-copy mmap readers.

#![blaze::sans_io]

use blaze_deflate::crc32;
use blaze_git_fetch::{Kind as ObjectKind, Oid};
use blaze_own::{
    Alloc, cap,
    planted::{NoPlant, Planted},
};

use crate::{
    ErrorKind, GitError, GitFile,
    guarded::{Scratch, Text},
    merkle::{B3Id, DualId, canonical_id, empty_tree_dual, file_b3},
    plant::GitEnginePlant,
    slab::{
        BGIX_MAGIC, BGOB_MAGIC, MAX_OBJECT_BYTES, MAX_ROWS, RecordHeader, SlabCodec, SlabCompression, SlabPayload,
        index_count, lookup_key, slab_header, u32_be, verify_crc, verify_fanout,
        verify_header, write_record,
    },
    storage::fields::{u16_le, u32_le, u64_le},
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
// Compaction is deferred until publication, so a transaction can exceed its trigger.
pub(crate) const MAX_WAL_BYTES: usize = 1 << 30;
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
fn dual_id(bytes: &[u8], at: usize) -> Option<DualId> {
    let fields = bytes.get(at..)?;
    Some(DualId {
        b3: B3Id(crate::read_array(fields)?),
        sha1: Oid(crate::read_array(fields.get(32..)?)?),
    })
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
pub fn write_slab_v2_header(out: &mut cap::Vec<u8>) -> Result<(), GitError> using alloc: Alloc<'_> {
    out.try_extend_from_slice(&slab_header(2))
        .map_err(|why| GitError::allocation(GitFile::Slab, out.len(), why))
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
    let offset = crate::offset(out.len());
    if offset >= (1u64 << 48) || body.len() > MAX_OBJECT_BYTES {
        return Err(GitError { file: file_tag, at: offset, kind: ErrorKind::BudgetExceeded });
    }
    if offset % 8 != 0 {
        return Err(GitError { file: file_tag, at: offset, kind: ErrorKind::Malformed });
    }
    if canonical_id(kind, body)? != id {
        return Err(GitError { file: file_tag, at: offset, kind: ErrorKind::ChecksumMismatch });
    }
    let mut hdr = [0u8; RECORD_V2_HEADER_LEN];
    let malformed = GitError { file: file_tag, at: offset, kind: ErrorKind::Malformed };
    hdr.get_mut(..32).ok_or(malformed)?.copy_from_slice(&id.b3.0);
    hdr.get_mut(32..52).ok_or(malformed)?.copy_from_slice(&id.sha1.0);
    hdr.get_mut(54..56).ok_or(malformed)?.copy_from_slice(&RECORD_V2_FLAG_HAS_GIT_SHA1.to_le_bytes());
    let (raw_len, stored_len, padded_len) =
        write_record(&mut hdr, kind, body, compression, file_tag, out)?;
    Ok(EncodedRecordV2 { id, offset, raw_len, stored_len, padded_len })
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
    if offset < crate::offset(SLAB_V2_HEADER_LEN) {
        return Err(GitError { file: file_tag, at: offset, kind: ErrorKind::Malformed });
    }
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
    write: impl FnMut(&[u8]),
) -> Result<RecordV2<'b>, GitError> using alloc: Alloc<'_> {
    let rec = RecordHeader::parse(bytes, offset, RECORD_V2_HEADER_LEN, file_tag)?;
    let (codec, payload, next_offset) = rec.decode(max_bytes, skip_crc_plant, plant, alloc, write)?;
    Ok(RecordV2 {
        id: dual_id(rec.hdr, 0).ok_or(GitError { file: file_tag, at: offset, kind: ErrorKind::Malformed })?,
        kind: rec.kind,
        codec,
        flags: u16_le(rec.hdr, 54),
        raw_len: rec.raw_len,
        stored_len: rec.stored_len,
        next_offset,
        payload,
    })
}

/// Append-only encoder for a `BGOB` v2 dual-hash object slab.
pub struct SlabV2Writer<'a> {
    slab_id: u16,
    compression: SlabCompression,
    buf: Scratch<'a, u8>,
    entries: Scratch<'a, DualIndexEntry>,
}

impl<'a> SlabV2Writer<'a> {
    pub fn new(slab_id: u16, compression: SlabCompression) -> Result<SlabV2Writer<'a>, GitError>
    using alloc: Alloc<'a> {
        let mut buf = Scratch::new();
        write_slab_v2_header(&mut buf)?;
        Ok(SlabV2Writer { slab_id, compression, buf, entries: Scratch::new() })
    }

    pub fn append(
        &mut self,
        id: DualId,
        kind: ObjectKind,
        body: &[u8],
    ) -> Result<DualIndexEntry, GitError> {
        if self.entries.len() >= MAX_ROWS {
            return Err(GitError { file: GitFile::Slab, at: crate::offset(self.buf.len()), kind: ErrorKind::BudgetExceeded });
        }
        with alloc = self.buf.alloc() {
            self.entries.try_reserve(1)
                .map_err(|why| GitError::allocation(GitFile::SlabIndex, self.entries.len(), why))?;
            let rec =
                encode_record_v2(id, kind, body, self.compression, GitFile::Slab, &mut self.buf)?;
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

    /// Verifies and appends exactly one pre-encoded, aligned `BGOB` v2 record.
    pub fn append_preencoded_record(
        &mut self,
        id: DualId,
        raw_len: u32,
        record_bytes_aligned: &[u8],
    ) -> Result<DualIndexEntry, GitError> {
        let record = with alloc = self.buf.alloc() {
            read_record(
                record_bytes_aligned, 0, MAX_OBJECT_BYTES, GitFile::Slab,
                GitEnginePlant::SkipSlabCrcCheck, NoPlant, |_| {},
            )?
        };
        if record.id != id || record.raw_len != raw_len || record.next_offset != record_bytes_aligned.len() {
            return Err(GitError { file: GitFile::Slab, at: crate::offset(self.buf.len()), kind: ErrorKind::Malformed });
        }
        self.append_verified(id, raw_len, record_bytes_aligned)
    }

    fn append_verified(
        &mut self,
        id: DualId,
        raw_len: u32,
        record_bytes_aligned: &[u8],
    ) -> Result<DualIndexEntry, GitError> {
        let offset = crate::offset(self.buf.len());
        if offset >= (1u64 << 48) || self.entries.len() >= MAX_ROWS
            || record_bytes_aligned.len() > (usize::MAX >> 1) - self.buf.len()
        {
            return Err(GitError { file: GitFile::Slab, at: offset, kind: ErrorKind::BudgetExceeded });
        }
        let entry = DualIndexEntry { id, slab_id: self.slab_id, offset, raw_len };
        with alloc = self.buf.alloc() {
            self.entries.try_reserve(1)
                .map_err(|why| GitError::allocation(GitFile::SlabIndex, self.entries.len(), why))?;
            self.buf.try_extend_from_slice(record_bytes_aligned)
                .map_err(|why| GitError::allocation(GitFile::Slab, self.buf.len(), why))?;
            self.entries.push(entry);
        }
        Ok(entry)
    }

    pub fn bytes(&self) -> &[u8] {
        &self.buf
    }

    pub fn entries(&self) -> &[DualIndexEntry] {
        &self.entries
    }

    pub fn into_parts(self) -> (Scratch<'a, u8>, Scratch<'a, DualIndexEntry>) {
        (self.buf, self.entries)
    }
}

/// Zero-copy reader over a mapped `BGOB` v2 slab.
#[derive(Clone, Copy)]
pub struct SlabV2Reader<'b> {
    bytes: &'b [u8],
}

impl<'b> SlabV2Reader<'b> {
    pub fn parse(bytes: &'b [u8]) -> Result<SlabV2Reader<'b>, GitError> {
        verify_header(bytes, SLAB_V2_HEADER_LEN, BGOB_MAGIC, 2, GitFile::Slab)?;
        if u64_le(bytes, 8) != 0 {
            return Err(GitError { file: GitFile::Slab, at: 8, kind: ErrorKind::Malformed });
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
        out: &mut cap::Vec<u8>,
    ) -> Result<RecordV2<'b>, GitError> {
        with alloc = alloc {
            self.read_at_planted(offset, max_bytes, out, NoPlant)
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
        let original_len = out.len();
        let mut pos = SLAB_V2_HEADER_LEN;
        while pos < self.bytes.len() {
            if out.len() - original_len >= MAX_ROWS {
                out.truncate(original_len);
                return Err(GitError { file: GitFile::Slab, at: crate::offset(pos), kind: ErrorKind::BudgetExceeded });
            }
            let rec = match read_record(
                self.bytes, crate::offset(pos), MAX_OBJECT_BYTES, GitFile::Slab,
                GitEnginePlant::SkipSlabCrcCheck, NoPlant, |_| {},
            ) {
                Ok(record) => record,
                Err(error) => {
                    out.truncate(original_len);
                    return Err(error);
                }
            };
            out.push(DualIndexEntry {
                id: rec.id,
                slab_id,
                offset: crate::offset(pos),
                raw_len: rec.raw_len,
            });
            pos = rec.next_offset;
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
    digest: B3Id,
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
    if entries.len() > MAX_ROWS {
        return Err(GitError { file: GitFile::SlabIndex, at: 8, kind: ErrorKind::BudgetExceeded });
    }
    let mut by_b3 = Scratch::with_capacity(entries.len());
    by_b3.extend_from_slice(entries);
    by_b3.sort_unstable_by(|a, b| a.id.b3.cmp(&b.id.b3));

    let mut unique: Scratch<'_, DualIndexEntry> = Scratch::with_capacity(by_b3.len());
    for e in by_b3.iter().copied() {
        if crate::index32(e.raw_len) > MAX_OBJECT_BYTES {
            return Err(GitError { file: GitFile::SlabIndex, at: e.offset, kind: ErrorKind::BudgetExceeded });
        }
        if e.offset >= (1u64 << 48) || e.offset < crate::offset(SLAB_V2_HEADER_LEN) || e.offset % 8 != 0 {
            return Err(GitError { file: GitFile::SlabIndex, at: e.offset, kind: ErrorKind::Malformed });
        }
        if let Some(prev) = unique.last() {
            if prev.id.b3 == e.id.b3 {
                if prev.id != e.id || prev.raw_len != e.raw_len {
                    return Err(GitError { file: GitFile::SlabIndex, at: e.offset, kind: ErrorKind::CasMismatch });
                }
                continue;
            }
        }
        unique.push(e);
    }

    let count: u32 = crate::narrow(unique.len(), GitError {
        file: GitFile::SlabIndex,
        at: 0,
        kind: ErrorKind::BudgetExceeded,
    })?;
    let n = unique.len();

    // Sort row indices by SHA-1 for the second fanout + binary-search table.
    let mut sha1_order = Scratch::with_capacity(n);
    for i in 0..count {
        sha1_order.push(i);
    }
    let sha1 = |i: u32| unique.get(crate::index32(i)).map(|entry| &entry.id.sha1);
    sha1_order.sort_unstable_by(|&a, &b| sha1(a).cmp(&sha1(b)));

    for (&a, &b) in sha1_order.iter().zip(sha1_order.iter().skip(1)) {
        if sha1(a) == sha1(b) {
            return Err(GitError { file: GitFile::SlabIndex, at: 0, kind: ErrorKind::CasMismatch });
        }
    }
    let total_bytes = n.checked_mul(124)
        .and_then(|len| len.checked_add(BGIX_V2_HEADER_LEN + 2 * BGIX_V2_FANOUT_LEN + 4))
        .filter(|&len| len <= (usize::MAX >> 1))
        .ok_or(GitError { file: GitFile::SlabIndex, at: 8, kind: ErrorKind::BudgetExceeded })?;
    out.reserve(total_bytes.min(64 << 20));

    // Header (16B).
    out.extend_from_slice(BGIX_MAGIC);
    out.extend_from_slice(&2u32.to_le_bytes());
    out.extend_from_slice(&count.to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());

    // 1. B3Id 256-entry BE fanout + sorted keys + row indices (identity `0..N` since rows are B3-sorted!).
    let mut running = 0u32;
    let mut keys = unique.iter().map(|entry| {
        let [first, ..] = entry.id.b3.0;
        first
    }).peekable();
    for byte in 0..256usize {
        while matches!(keys.peek(), Some(&first) if usize::from(first) <= byte) {
            running += 1;
            let _ = keys.next();
        }
        out.extend_from_slice(&running.to_be_bytes());
    }
    for e in unique.iter() {
        out.extend_from_slice(&e.id.b3.0);
    }
    for row_idx in 0..count {
        out.extend_from_slice(&row_idx.to_le_bytes());
    }

    // 2. SHA-1 256-entry BE fanout + sorted keys + row indices.
    let mut running_s = 0u32;
    let malformed = GitError { file: GitFile::SlabIndex, at: 8, kind: ErrorKind::Malformed };
    let mut indices = sha1_order.iter().copied().peekable();
    for byte in 0..256usize {
        while let Some(&idx) = indices.peek() {
            let [first, ..] = sha1(idx).ok_or(malformed)?.0;
            if usize::from(first) > byte {
                break;
            }
            running_s += 1;
            let _ = indices.next();
        }
        out.extend_from_slice(&running_s.to_be_bytes());
    }
    for &row_idx in sha1_order.iter() {
        out.extend_from_slice(&sha1(row_idx).ok_or(malformed)?.0);
    }
    for &row_idx in sha1_order.iter() {
        out.extend_from_slice(&row_idx.to_le_bytes());
    }

    // 3. Dense 64-byte rows table: b3[32] | sha1[20] | packed_loc(u64 LE) | raw_len(u32 LE).
    for e in unique.iter() {
        out.extend_from_slice(&e.id.b3.0);
        out.extend_from_slice(&e.id.sha1.0);
        let packed = (u64::from(e.slab_id) << 48) | e.offset;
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
    digest: B3Id,
}

impl<'b> DualIndex<'b> {
    /// This entry point exposes row lookups too, so it requires full verification.
    pub fn parse_header_fast(bytes: &'b [u8], max_entries: u32) -> Result<DualIndex<'b>, GitError> {
        let min_len = BGIX_V2_HEADER_LEN + 2 * BGIX_V2_FANOUT_LEN + 4;
        let count = index_count(bytes, min_len, 2, max_entries)?;
        let n = crate::index32(count);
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

        if u32_le(bytes, 12) != 0 {
            return Err(GitError { file: GitFile::SlabIndex, at: 12, kind: ErrorKind::Malformed });
        }
        verify_crc(bytes, GitFile::SlabIndex)?;
        let idx = DualIndex { bytes, count, digest: file_b3(bytes) };
        idx.verify_table(b3_fanout_off, idx.b3_keys_off(), idx.b3_rows_off(), 32)?;
        idx.verify_table(sha1_fanout_off, idx.sha1_keys_off(), idx.sha1_rows_off(), 20)?;
        Ok(idx)
    }

    fn verify_table(&self, fanout: usize, keys: usize, rows: usize, width: usize) -> Result<(), GitError> {
        let mut i = 0usize;
        let mut previous: Option<&[u8]> = None;
        for byte in 0..256usize {
            let end = crate::index32(u32_be(self.bytes, fanout + byte * 4));
            while i < end {
                let key_off = keys + i * width;
                let key = self.bytes.get(key_off..key_off + width).ok_or(GitError {
                    file: GitFile::SlabIndex, at: crate::offset(key_off), kind: ErrorKind::Malformed,
                })?;
                let row_off = rows + i * 4;
                let row_idx = u32_le(self.bytes, row_off);
                if key.first().copied().map(usize::from) != Some(byte)
                    || matches!(previous, Some(prev) if prev >= key)
                    || row_idx >= self.count
                {
                    return Err(GitError { file: GitFile::SlabIndex, at: crate::offset(key_off), kind: ErrorKind::Malformed });
                }
                previous = Some(key);
                let row = self.row(row_idx);
                let matches = if width == 32 {
                    crate::index32(row_idx) == i && key == row.id.b3.0.as_slice()
                } else {
                    key == row.id.sha1.0.as_slice()
                };
                if !matches || row.offset < crate::offset(SLAB_V2_HEADER_LEN) || row.offset % 8 != 0
                    || crate::index32(row.raw_len) > MAX_OBJECT_BYTES
                {
                    return Err(GitError { file: GitFile::SlabIndex, at: crate::offset(row_off), kind: ErrorKind::Malformed });
                }
                i += 1;
            }
        }
        Ok(())
    }

    /// Parses and CRC-32-verifies the entire `BGIX` v2 buffer.
    pub fn parse(bytes: &'b [u8], max_entries: u32) -> Result<DualIndex<'b>, GitError> {
        DualIndex::parse_header_fast(bytes, max_entries)
    }

    #[inline]
    pub fn proof(&self) -> VerifiedDualIndex {
        let trailer_crc = u32_le(self.bytes, self.bytes.len() - 4);
        VerifiedDualIndex { len: self.bytes.len(), count: self.count, trailer_crc, digest: self.digest }
    }

    #[inline]
    pub fn from_verified(bytes: &'b [u8], proof: VerifiedDualIndex) -> Result<DualIndex<'b>, GitError> {
        if bytes.len() != proof.len {
            return Err(GitError { file: GitFile::SlabIndex, at: 0, kind: ErrorKind::Malformed });
        }
        // A detached proof has no borrow tying it to this mapping.
        if file_b3(bytes) != proof.digest {
            return Err(GitError { file: GitFile::SlabIndex, at: 0, kind: ErrorKind::ChecksumMismatch });
        }
        Ok(DualIndex { bytes, count: proof.count, digest: proof.digest })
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
        self.b3_keys_off() + crate::index32(self.count) * 32
    }

    #[inline]
    fn sha1_fanout_off(&self) -> usize {
        self.b3_rows_off() + crate::index32(self.count) * 4
    }

    #[inline]
    fn sha1_keys_off(&self) -> usize {
        self.sha1_fanout_off() + BGIX_V2_FANOUT_LEN
    }

    #[inline]
    fn sha1_rows_off(&self) -> usize {
        self.sha1_keys_off() + crate::index32(self.count) * 20
    }

    #[inline]
    fn rows_table_off(&self) -> usize {
        self.sha1_rows_off() + crate::index32(self.count) * 4
    }

    /// An out-of-range row has offset zero, inside the reserved slab header.
    #[inline]
    pub fn row(&self, row_idx: u32) -> DualIndexRow {
        if row_idx >= self.count {
            return DualIndexRow { id: DualId::ZERO, slab_id: 0, offset: 0, raw_len: 0 };
        }
        let off = self.rows_table_off() + crate::index32(row_idx) * BGIX_V2_ROW_LEN;
        let Some(id) = dual_id(self.bytes, off) else {
            return DualIndexRow { id: DualId::ZERO, slab_id: 0, offset: 0, raw_len: 0 };
        };
        let packed = u64_le(self.bytes, off + 52);
        let raw_len = u32_le(self.bytes, off + 60);
        DualIndexRow {
            id,
            slab_id: u16_le(self.bytes, off + 58),
            offset: packed & 0x0000_FFFF_FFFF_FFFF,
            raw_len,
        }
    }

    /// O(log N) lookup by native BLAKE3 [`B3Id`] with zero allocations.
    pub fn lookup_b3(&self, id: &B3Id) -> Option<DualIndexRow> {
        let idx = lookup_key(self.bytes, BGIX_V2_HEADER_LEN, self.b3_keys_off(), &id.0)?;
        Some(self.row(u32_le(self.bytes, self.b3_rows_off() + crate::index32(idx) * 4)))
    }

    /// O(log N) lookup by Git SHA-1 [`Oid`] with zero allocations.
    pub fn lookup_sha1(&self, oid: &Oid) -> Option<DualIndexRow> {
        let idx = lookup_key(self.bytes, self.sha1_fanout_off(), self.sha1_keys_off(), &oid.0)?;
        Some(self.row(u32_le(self.bytes, self.sha1_rows_off() + crate::index32(idx) * 4)))
    }
}

// ---------------------------------------------------------------------------
// `BGWL` v1 Append-Only Write-Ahead Log (`objects/wal.bgwl`)
// ---------------------------------------------------------------------------

/// Writes the 16-byte `BGWL` v1 WAL header into `out`.
pub fn write_wal_header(base_index_crc: u32, out: &mut Scratch<'_, u8>) -> Result<(), GitError> {
    with alloc = out.alloc() {
        out.try_extend_from_slice(&wal_header(base_index_crc))
            .map_err(|why| GitError::allocation(GitFile::Wal, out.len(), why))
    }
}

pub(crate) fn wal_header(base_index_crc: u32) -> [u8; WAL_HEADER_LEN] {
    let [b, g, w, l] = *BGWL_MAGIC;
    let [c0, c1, c2, c3] = base_index_crc.to_le_bytes();
    [b, g, w, l, 1, 0, 0, 0, c0, c1, c2, c3, 0, 0, 0, 0]
}

/// Appends one `BGOB` v2 record to a `BGWL` v1 WAL byte buffer.
pub fn append_wal_record(
    id: DualId,
    kind: ObjectKind,
    body: &[u8],
    compression: SlabCompression,
    wal_buf: &mut Scratch<'_, u8>,
) -> Result<EncodedRecordV2, GitError> {
    with alloc = wal_buf.alloc() {
        encode_record_v2(id, kind, body, compression, GitFile::Wal, wal_buf)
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
        let valid_len: usize = crate::narrow(wal_valid_len, GitError {
            file: GitFile::Wal,
            at: wal_valid_len,
            kind: ErrorKind::Malformed,
        })?;
        if valid_len < WAL_HEADER_LEN {
            return Err(GitError {
                file: GitFile::Wal,
                at: wal_valid_len,
                kind: ErrorKind::Malformed,
            });
        }
        let slice = bytes.get(..valid_len).ok_or(GitError {
            file: GitFile::Wal, at: wal_valid_len, kind: ErrorKind::Malformed,
        })?;
        if valid_len > MAX_WAL_BYTES {
            return Err(GitError { file: GitFile::Wal, at: wal_valid_len, kind: ErrorKind::BudgetExceeded });
        }
        verify_header(slice, WAL_HEADER_LEN, BGWL_MAGIC, 1, GitFile::Wal)?;
        if valid_len % 8 != 0 || u32_le(slice, 12) != 0 {
            return Err(GitError { file: GitFile::Wal, at: wal_valid_len, kind: ErrorKind::Malformed });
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
        crate::offset(self.bytes.len())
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
        out: &mut cap::Vec<u8>,
    ) -> Result<RecordV2<'b>, GitError> {
        self.read_at_planted(offset, max_bytes, alloc, out, NoPlant)
    }

    /// Reads the record at `offset` with an optional planted-bug control (`SkipWalCrcCheck`).
    pub fn read_at_planted<'a, P: Planted<GitEnginePlant>>(
        &self,
        offset: u64,
        max_bytes: usize,
        alloc: Alloc<'a>,
        out: &mut cap::Vec<u8>,
        plant: P,
    ) -> Result<RecordV2<'b>, GitError> {
        with alloc = alloc {
            read_record_v2_planted(
                self.bytes,
                offset,
                max_bytes,
                GitFile::Wal,
                GitEnginePlant::SkipWalCrcCheck,
                out,
                plant,
            )
        }
    }

    /// Scans and verifies every committed record in `WAL_HEADER_LEN..valid_len` (`NoPlant`).
    pub fn scan_records<'a>(&self, out: &mut Scratch<'a, WalEntry>) -> Result<(), GitError> {
        with alloc = out.alloc() { self.scan_records_planted(out, NoPlant) }
    }

    /// Scans and verifies every committed record in `WAL_HEADER_LEN..valid_len`, allowing a
    /// planted-bug control (`SkipWalCrcCheck`) in DST oracle controls.
    pub fn scan_records_planted<P: Planted<GitEnginePlant>>(
        &self,
        out: &mut cap::Vec<WalEntry>,
        plant: P,
    ) -> Result<(), GitError> using alloc: Alloc<'_> {
        let start = out.len();
        let result = self.scan_into(out, plant);
        if result.is_err() {
            out.truncate(start);
        }
        result
    }

    fn scan_into<P: Planted<GitEnginePlant>>(
        &self,
        out: &mut cap::Vec<WalEntry>,
        plant: P,
    ) -> Result<(), GitError> using alloc: Alloc<'_> {
        let start = out.len();
        let mut pos = WAL_HEADER_LEN;
        while pos < self.bytes.len() {
            if out.len() - start >= MAX_ROWS {
                return Err(GitError { file: GitFile::Wal, at: crate::offset(pos), kind: ErrorKind::BudgetExceeded });
            }
            let rec = read_record(
                self.bytes, crate::offset(pos), MAX_OBJECT_BYTES, GitFile::Wal,
                GitEnginePlant::SkipWalCrcCheck, plant, |_| {},
            )?;
            let record_len: u32 = crate::narrow(rec.next_offset - pos, GitError {
                file: GitFile::Wal, at: crate::offset(pos), kind: ErrorKind::BudgetExceeded,
            })?;
            out.push(WalEntry {
                id: rec.id,
                kind: rec.kind,
                offset: crate::offset(pos),
                raw_len: rec.raw_len,
                record_len,
            });
            pos = rec.next_offset;
        }
        // The driver builds both lookup maps from this sequence. Neither key may
        // overwrite a different identity, even if both record CRCs are valid.
        let entries = out.get(start..).ok_or(GitError {
            file: GitFile::Wal, at: crate::offset(pos), kind: ErrorKind::Malformed,
        })?;
        let mut order = Scratch::with_capacity(entries.len());
        for entry in entries {
            order.push(entry);
        }
        for by_b3 in [true, false] {
            order.sort_unstable_by(|a, b| {
                if by_b3 {
                    a.id.b3.cmp(&b.id.b3)
                } else {
                    a.id.sha1.cmp(&b.id.sha1)
                }
            });
            for (a, b) in order.iter().zip(order.iter().skip(1)) {
                if (a.id.b3 == b.id.b3 || a.id.sha1 == b.id.sha1)
                    && (a.id != b.id || a.kind != b.kind || a.raw_len != b.raw_len)
                {
                    return Err(GitError { file: GitFile::Wal, at: b.offset, kind: ErrorKind::CasMismatch });
                }
            }
        }
        Ok(())
    }
}

/// Output of pure sans-IO WAL compaction ([`compact_wal_to_slab_v2`]).
pub struct CompactedWal<'a> {
    pub new_slab_id: u16,
    pub slab_bytes: Scratch<'a, u8>,
    pub index_bytes: Scratch<'a, u8>,
    pub fresh_wal_bytes: Scratch<'a, u8>,
    pub objects_compacted: u32,
    pub total_indexed: u32,
}

/// Pure sans-IO compaction of all committed `BGWL` v1 WAL records into a new immutable `BGOB` v2
/// slab (`new_slab_id`) + merged `BGIX` v2 dual-key index + fresh empty `BGWL` v1 WAL header.
///
/// The destination slab ID must be unused by the current index. Copies verified aligned
/// records directly from WAL bytes without recompressing or re-hashing.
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

    let mut slab_writer = SlabV2Writer::new(new_slab_id, SlabCompression::RawOnly)?;
    let mut all_entries = Scratch::new();

    if let Some(idx) = existing_index {
        let max_hint = (64 << 20) / core::mem::size_of::<DualIndexEntry>();
        all_entries.reserve(crate::index32(idx.len()).saturating_add(wal_entries.len()).min(MAX_ROWS).min(max_hint));
        for i in 0..idx.len() {
            let row = idx.row(i);
            // Replacing an indexed slab would strand its objects at the old offsets.
            // In particular, a saturating next-ID counter can reuse u16::MAX.
            if row.slab_id == new_slab_id {
                return Err(GitError {
                    file: GitFile::SlabIndex,
                    at: crate::offset(idx.rows_table_off() + crate::index32(i) * BGIX_V2_ROW_LEN + 52),
                    kind: ErrorKind::CasMismatch,
                });
            }
            all_entries.push(DualIndexEntry {
                id: row.id,
                slab_id: row.slab_id,
                offset: row.offset,
                raw_len: row.raw_len,
            });
        }
    }

    let wal_bytes = wal.committed_bytes();
    for e in wal_entries.iter() {
        if let Some(row) = existing_index.and_then(|idx| idx.lookup_b3(&e.id.b3)) {
            if row.id != e.id || row.raw_len != e.raw_len {
                return Err(GitError { file: GitFile::Wal, at: e.offset, kind: ErrorKind::CasMismatch });
            }
            continue;
        }
        if all_entries.len() >= MAX_ROWS {
            return Err(GitError { file: GitFile::SlabIndex, at: e.offset, kind: ErrorKind::BudgetExceeded });
        }
        let malformed = GitError { file: GitFile::Wal, at: e.offset, kind: ErrorKind::Malformed };
        let start: usize = crate::narrow(e.offset, malformed)?;
        let end = start.checked_add(crate::index32(e.record_len)).ok_or(malformed)?;
        let record = wal_bytes.get(start..end).ok_or(malformed)?;
        let idx_entry = slab_writer.append_verified(e.id, e.raw_len, record)?;
        all_entries.push(idx_entry);
    }

    let objects_compacted: u32 = crate::narrow(slab_writer.entries().len(), GitError {
        file: GitFile::Wal, at: wal.valid_len(), kind: ErrorKind::BudgetExceeded,
    })?;
    let (slab_bytes, _) = slab_writer.into_parts();
    let mut index_bytes = Scratch::new();
    let total_indexed = encode_dual_index(&all_entries, &mut index_bytes)?;
    let new_index_crc = u32_le(&index_bytes, index_bytes.len() - 4);
    let mut fresh_wal_bytes = Scratch::new();
    write_wal_header(new_index_crc, &mut fresh_wal_bytes)?;

    Ok(CompactedWal {
        new_slab_id,
        slab_bytes,
        index_bytes,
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
    pub head_ref: Text<'a>,
    pub flags: u16,
}

fn validate_workspace(wal_len: u64, head_ref: &str, flags: u16) -> Result<(), GitError> {
    let file = GitFile::WorkspaceSuperblock;
    if wal_len > crate::offset(MAX_WAL_BYTES) {
        return Err(GitError { file, at: 16, kind: ErrorKind::BudgetExceeded });
    }
    if wal_len < crate::offset(WAL_HEADER_LEN) || wal_len % 8 != 0 {
        return Err(GitError { file, at: 16, kind: ErrorKind::Malformed });
    }
    if !head_ref.is_empty() && !crate::refs::valid_ref_name(head_ref.as_bytes()) {
        return Err(GitError { file, at: crate::offset(BGWS_FIXED_LEN), kind: ErrorKind::Malformed });
    }
    if flags & !(BGWS_FLAG_TRANSACTION | BGWS_FLAG_DETACHED) != 0
        || (flags & BGWS_FLAG_DETACHED != 0) != head_ref.is_empty()
    {
        return Err(GitError { file, at: 234, kind: ErrorKind::Malformed });
    }
    Ok(())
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
            head_ref: Text::from_str_in(head_ref, alloc),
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
            head_ref: Text::from_str_in(self.head_ref.as_str(), alloc),
            flags: self.flags,
        }
    }

    /// Encodes this superblock with its trailing CRC-32 into `out` (cleared first).
    pub fn encode(&self, out: &mut Scratch<'_, u8>) -> Result<(), GitError> {
        with alloc = out.alloc() { self.encode_into(out) }
    }

    fn encode_into(&self, out: &mut cap::Vec<u8>) -> Result<(), GitError> using alloc: Alloc<'_> {
        let ref_bytes = self.head_ref.as_str().as_bytes();
        let ref_len: u16 = crate::narrow(ref_bytes.len(), GitError {
            file: GitFile::WorkspaceSuperblock,
            at: 0,
            kind: ErrorKind::BudgetExceeded,
        })?;
        // Callers update head_ref independently. Derive its redundant flag at serialization.
        let flags = if ref_bytes.is_empty() {
            self.flags | BGWS_FLAG_DETACHED
        } else {
            self.flags & !BGWS_FLAG_DETACHED
        };
        validate_workspace(self.wal_valid_len, self.head_ref.as_str(), flags)?;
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
        out.extend_from_slice(&flags.to_le_bytes());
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
            head_ref: Text::from_str_in(view.head_ref(), alloc),
            flags: view.flags(),
        })
    }
}

/// Zero-copy, zero-alloc view over a verified `BGWS` v1 superblock buffer (for O(1) `blaze check`
/// pread certificate fast-path!).
#[derive(Clone, Copy, Debug)]
pub struct WorkspaceSuperblockView<'b> {
    bytes: &'b [u8],
    head_ref: &'b str,
}

impl<'b> WorkspaceSuperblockView<'b> {
    pub fn parse(bytes: &'b [u8]) -> Result<WorkspaceSuperblockView<'b>, GitError> {
        verify_header(bytes, BGWS_FIXED_LEN + 4, BGWS_MAGIC, 1, GitFile::WorkspaceSuperblock)?;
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
        verify_crc(bytes, GitFile::WorkspaceSuperblock)?;
        let malformed = GitError {
            file: GitFile::WorkspaceSuperblock,
            at: crate::offset(BGWS_FIXED_LEN),
            kind: ErrorKind::Malformed,
        };
        let raw_ref = bytes.get(BGWS_FIXED_LEN..body_end).ok_or(malformed)?;
        let head_ref = core::str::from_utf8(raw_ref).map_err(|error| GitError {
            at: malformed.at + crate::offset(error.valid_up_to()), ..malformed
        })?;
        let view = WorkspaceSuperblockView { bytes, head_ref };
        validate_workspace(view.wal_valid_len(), head_ref, view.flags())?;
        Ok(view)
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
        dual_id(self.bytes, 24).unwrap_or(DualId::ZERO)
    }

    #[inline]
    pub fn head_tree(&self) -> DualId {
        dual_id(self.bytes, 76).unwrap_or(DualId::ZERO)
    }

    #[inline]
    pub fn index_tree(&self) -> DualId {
        dual_id(self.bytes, 128).unwrap_or(DualId::ZERO)
    }

    #[inline]
    pub fn work_tree(&self) -> DualId {
        dual_id(self.bytes, 180).unwrap_or(DualId::ZERO)
    }

    #[inline]
    pub fn flags(&self) -> u16 {
        // Early bgit v1 writers signalled detached HEAD only by an empty name.
        let flags = u16_le(self.bytes, 234);
        if self.head_ref.is_empty() { flags | BGWS_FLAG_DETACHED } else { flags }
    }

    #[inline]
    pub fn head_ref(&self) -> &'b str {
        self.head_ref
    }
}
