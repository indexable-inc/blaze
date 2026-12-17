//! Native `.bgit` on-disk binary formats — pure sans-IO encoders and zero-copy mmap readers.
//!
//! Designed for the macOS / APFS hardware floor:
//! - [`SlabWriter`] / [`SlabReader`] (`BGOB` v1): 8-byte-aligned append-only object slab storing
//!   objects either `Raw` (zero-copy `&[u8]` slice directly from mmap!) or `Zstd` (`blaze-zstd`,
//!   ~10x faster than zlib on Apple Silicon), with per-record CRC-32 integrity checks.
//! - [`SlabIndexWriter`] / [`SlabIndex`] (`BGIX` v1): 256-entry fanout + sorted 20-byte OIDs +
//!   packed `(slab_id: u16, offset: u48)` + `raw_len: u32` + CRC-32 trailer. O(log N) binary
//!   search directly over mmap with zero heap allocations.
//! - [`RefTableWriter`] / [`RefTable`] (`BGRF` v1): single atomic binary file holding `HEAD` +
//!   sorted refs + symrefs + pre-peeled tag OIDs + CRC-32 trailer.
//! - [`CommitGraphWriter`] (`CGPH` v1): standard Git binary commit-graph writer with exact
//!   topological generation numbers, directly readable by [`crate::commit_graph::CommitGraphLayer`]
//!   and standard `git`.

#![blaze::sans_io]

use blaze_deflate::crc32;
use blaze_git_fetch::{Kind as ObjectKind, Oid, oid_of};
use blaze_hash::{BuildKeyHasher, cap::Map};
use blaze_own::{
    Alloc, AllocFailure, cap,
    planted::{NoPlant, Planted},
};
use blaze_zstd::{CompressOpts, ZstdError, ZstdLimits, compress_in, decompress_in};

use crate::{
    ErrorKind, GitError, GitFile,
    commit_graph::MAX_PARENTS,
    guarded::{Scratch, Text, guard},
    plant::GitEnginePlant,
    refs::valid_ref_name,
    storage::{ObjectStore, RefEntry, RefTarget, kind_from_u8, kind_to_u8, fields::{u16_le, u32_le, u64_le}},
};

pub const BGOB_MAGIC: &[u8; 4] = b"BGOB";
pub const BGIX_MAGIC: &[u8; 4] = b"BGIX";
pub const BGRF_MAGIC: &[u8; 4] = b"BGRF";
pub const SLAB_HEADER_LEN: usize = 16;
pub const RECORD_HEADER_LEN: usize = 36;
pub(crate) const MAX_OBJECT_BYTES: usize = 512 << 20;
// Bound secondary tables even when the caller supplies a permissive limit.
pub(crate) const MAX_ROWS: usize = crate::index32(crate::Limits::SHIPPED.most_index_entries);
const MAX_GRAPH_PARENTS: usize = 4 * MAX_ROWS;

/// Storage compression codec for one record in a `BGOB` slab.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum SlabCodec {
    Raw = 0,
    Zstd = 1,
}

impl SlabCodec {
    fn from_u8(v: u8) -> Option<SlabCodec> {
        match v {
            0 => Some(SlabCodec::Raw),
            1 => Some(SlabCodec::Zstd),
            _ => None,
        }
    }
}

#[inline]
fn align8(n: usize) -> Option<usize> {
    n.checked_add(7).map(|v| v & !7)
}

#[inline]
pub(crate) fn u32_be(b: &[u8], at: usize) -> u32 {
    // Fanout tables are length-validated before lookup. Reject a short row as over budget.
    b.get(at..).and_then(crate::read_array::<4>).map(u32::from_be_bytes).unwrap_or(u32::MAX)
}

/// Compression policy for [`SlabWriter`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SlabCompression {
    /// Store every object uncompressed (fastest zero-copy mmap reads).
    RawOnly,
    /// Store small/incompressible objects `Raw` and compressible objects >= 128B with `blaze-zstd`.
    AutoZstd,
}

/// One index entry emitted by [`SlabWriter::append`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SlabIndexEntry {
    pub oid: Oid,
    pub slab_id: u16,
    pub offset: u64,
    pub raw_len: u32,
}

/// Metrics returned by [`encode_slab_record_with_oid`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct EncodedSlabRecord {
    pub oid: Oid,
    pub raw_len: u32,
    pub stored_len: u32,
}

/// Writes the 16-byte `BGOB` v1 file header into `out`.
pub fn write_slab_header(out: &mut Scratch<'_, u8>) -> Result<(), GitError> {
    with alloc = out.alloc() {
        out.try_extend_from_slice(&slab_header(1))
            .map_err(|why| GitError::allocation(GitFile::Slab, out.len(), why))
    }
}

pub(crate) fn slab_header(version: u32) -> [u8; SLAB_HEADER_LEN] {
    let [a, b, c, d] = *BGOB_MAGIC;
    let [v0, v1, v2, v3] = version.to_le_bytes();
    [a, b, c, d, v0, v1, v2, v3, 0, 0, 0, 0, 0, 0, 0, 0]
}

/// Encodes one standalone 8-byte-aligned `BGOB` v1 object record into `out` (appending).
///
/// Pure and self-contained so a multi-core driver can compress many objects in parallel and
/// concatenate the resulting slices in deterministic OID order after [`write_slab_header`],
/// producing byte-for-byte identical slabs to [`SlabWriter`].
pub fn encode_slab_record_with_oid(
    oid: Oid,
    kind: ObjectKind,
    body: &[u8],
    compression: SlabCompression,
    out: &mut Scratch<'_, u8>,
) -> Result<EncodedSlabRecord, GitError> {
    if oid_of(kind, body) != oid {
        return Err(GitError {
            file: GitFile::Slab,
            at: crate::offset(out.len()),
            kind: ErrorKind::ChecksumMismatch,
        });
    }
    with alloc = out.alloc() { encode_slab_record(oid, kind, body, compression, out) }
}

fn encode_slab_record(
    oid: Oid,
    kind: ObjectKind,
    body: &[u8],
    compression: SlabCompression,
    out: &mut cap::Vec<u8>,
) -> Result<EncodedSlabRecord, GitError> using alloc: Alloc<'_> {
    let mut hdr = [0u8; RECORD_HEADER_LEN];
    hdr.get_mut(..20).ok_or(GitError {
        file: GitFile::Slab, at: 0, kind: ErrorKind::Malformed,
    })?.copy_from_slice(&oid.0);
    let (raw_len, stored_len, _) =
        write_record(&mut hdr, kind, body, compression, GitFile::Slab, out)?;
    Ok(EncodedSlabRecord { oid, raw_len, stored_len })
}

// Both slab versions end the header in kind, codec, flags, lengths and CRC.
// Callers initialize the version-specific IDs and flags.
const RECORD_TAIL: usize = 16;

fn codec_error(error: ZstdError) -> ErrorKind {
    match error {
        ZstdError::ChecksumMismatch { .. } => ErrorKind::ChecksumMismatch,
        ZstdError::Alloc(_) | ZstdError::WindowTooLarge { .. }
        | ZstdError::OutputTooLarge { .. } | ZstdError::TooManyFrames { .. } => ErrorKind::BudgetExceeded,
        ZstdError::BadMagic | ZstdError::Truncated | ZstdError::ReservedBitSet
        | ZstdError::UnsupportedDictionary { .. } | ZstdError::BadBlockType
        | ZstdError::BlockTooLarge { .. } | ZstdError::CorruptLiterals
        | ZstdError::CorruptHuffman | ZstdError::CorruptFse | ZstdError::CorruptSequences
        | ZstdError::BadOffset { .. } | ZstdError::ContentSizeMismatch { .. } => ErrorKind::Compression,
    }
}

pub(crate) fn write_record(
    hdr: &mut [u8],
    kind: ObjectKind,
    body: &[u8],
    compression: SlabCompression,
    file: GitFile,
    out: &mut cap::Vec<u8>,
) -> Result<(u32, u32, u32), GitError> using alloc: Alloc<'_> {
    let budget = GitError { file, at: crate::offset(out.len()), kind: ErrorKind::BudgetExceeded };
    if body.len() > MAX_OBJECT_BYTES {
        return Err(budget);
    }
    if out.len() % 8 != 0 {
        return Err(GitError { kind: ErrorKind::Malformed, ..budget });
    }
    let raw_len: u32 = crate::narrow(body.len(), budget)?;
    let mut zstd_buf = None;
    let codec = match compression {
        SlabCompression::RawOnly => SlabCodec::Raw,
        SlabCompression::AutoZstd if body.len() >= 128 => {
            match compress_in(body, CompressOpts::FAST, alloc) {
                Ok(c) if c.len() + 16 < body.len() => {
                    zstd_buf = Some(c);
                    SlabCodec::Zstd
                }
                Ok(_) => SlabCodec::Raw,
                Err(error) => return Err(GitError { kind: codec_error(error), ..budget }),
            }
        }
        SlabCompression::AutoZstd => SlabCodec::Raw,
    };
    let payload: &[u8] = zstd_buf.as_deref().unwrap_or(body);
    let stored_len: u32 = crate::narrow(payload.len(), budget)?;
    let malformed = GitError { kind: ErrorKind::Malformed, ..budget };
    let tail = hdr.len().checked_sub(RECORD_TAIL).ok_or(malformed)?;
    let fields = hdr.get_mut(tail..).ok_or(malformed)?;
    let codec_byte = match codec {
        SlabCodec::Raw => 0,
        SlabCodec::Zstd => 1,
    };
    fields.get_mut(..2).ok_or(malformed)?.copy_from_slice(&[kind_to_u8(kind), codec_byte]);
    fields.get_mut(4..8).ok_or(malformed)?.copy_from_slice(&raw_len.to_le_bytes());
    fields.get_mut(8..12).ok_or(malformed)?.copy_from_slice(&stored_len.to_le_bytes());
    let crc = record_crc(hdr.get(..tail + 12).ok_or(malformed)?, payload);
    hdr.get_mut(tail + 12..).ok_or(malformed)?.copy_from_slice(&crc.to_le_bytes());

    let rec_len = hdr.len().checked_add(payload.len()).ok_or(budget)?;
    let padded = align8(rec_len).ok_or(budget)?;
    let padded_len: u32 = crate::narrow(padded, budget)?;
    if padded > (usize::MAX >> 1) - out.len()
        || (file == GitFile::Wal && out.len() + padded > crate::wal::MAX_WAL_BYTES)
    {
        return Err(budget);
    }
    out.try_reserve(padded).map_err(|error| match error {
        AllocFailure::CapacityOverflow { .. } | AllocFailure::Refused { .. } => budget,
    })?;
    out.extend_from_slice(hdr);
    out.extend_from_slice(payload);
    for _ in rec_len..padded {
        out.push(0);
    }
    Ok((raw_len, stored_len, padded_len))
}

fn record_crc(header: &[u8], payload: &[u8]) -> u32 {
    let mut crc = blaze_deflate::Crc32::new();
    crc.update(header);
    crc.update(payload);
    crc.finish()
}

/// Append-only encoder for a `BGOB` v1 object slab.
pub struct SlabWriter<'a> {
    slab_id: u16,
    compression: SlabCompression,
    buf: Scratch<'a, u8>,
    entries: Scratch<'a, SlabIndexEntry>,
    raw_bytes_total: u64,
    stored_bytes_total: u64,
}

impl<'a> SlabWriter<'a> {
    pub fn new(slab_id: u16, compression: SlabCompression, alloc: Alloc<'a>) -> Result<SlabWriter<'a>, GitError> {
        let mut buf = Scratch::new_in(alloc);
        write_slab_header(&mut buf)?;
        Ok(SlabWriter {
            slab_id,
            compression,
            buf,
            entries: Scratch::new_in(alloc),
            raw_bytes_total: 0,
            stored_bytes_total: 0,
        })
    }

    /// Appends `(kind, body)` to the slab and returns its [`SlabIndexEntry`].
    pub fn append(&mut self, kind: ObjectKind, body: &[u8]) -> Result<SlabIndexEntry, GitError> {
        let oid = oid_of(kind, body);
        self.append_verified(oid, kind, body)
    }

    /// Appends an object whose SHA-1 `oid` is already known.
    pub fn append_with_oid(
        &mut self,
        oid: Oid,
        kind: ObjectKind,
        body: &[u8],
    ) -> Result<SlabIndexEntry, GitError> {
        if oid_of(kind, body) != oid {
            return Err(GitError {
                file: GitFile::Slab,
                at: crate::offset(self.buf.len()),
                kind: ErrorKind::ChecksumMismatch,
            });
        }
        self.append_verified(oid, kind, body)
    }

    fn append_verified(
        &mut self,
        oid: Oid,
        kind: ObjectKind,
        body: &[u8],
    ) -> Result<SlabIndexEntry, GitError> {
        let offset = crate::offset(self.buf.len());
        if offset >= (1u64 << 48) || self.entries.len() >= MAX_ROWS {
            return Err(GitError {
                file: GitFile::Slab,
                at: offset,
                kind: ErrorKind::BudgetExceeded,
            });
        }
        let rec = with alloc = self.buf.alloc() {
            self.entries.try_reserve(1)
                .map_err(|why| GitError::allocation(GitFile::SlabIndex, self.entries.len(), why))?;
            encode_slab_record(oid, kind, body, self.compression, &mut self.buf)?
        };
        self.raw_bytes_total = self.raw_bytes_total.saturating_add(u64::from(rec.raw_len));
        self.stored_bytes_total = self.stored_bytes_total.saturating_add(u64::from(rec.stored_len));

        let entry = SlabIndexEntry { oid, slab_id: self.slab_id, offset, raw_len: rec.raw_len };
        self.entries.push_in(entry);
        Ok(entry)
    }

    pub fn bytes(&self) -> &[u8] {
        &self.buf
    }

    pub fn entries(&self) -> &[SlabIndexEntry] {
        &self.entries
    }

    pub fn raw_bytes_total(&self) -> u64 {
        self.raw_bytes_total
    }

    pub fn stored_bytes_total(&self) -> u64 {
        self.stored_bytes_total
    }

    pub fn into_parts(self) -> (Scratch<'a, u8>, Scratch<'a, SlabIndexEntry>) {
        (self.buf, self.entries)
    }
}

/// Decoded payload from [`SlabReader::read_at`]: either a zero-copy borrow into the mmap (`Raw`)
/// or decompressed into the caller's `out` buffer (`Zstd`).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SlabPayload<'b> {
    /// Zero-copy slice directly inside the slab bytes!
    Borrowed(&'b [u8]),
    /// Decompressed bytes were written into the caller's `out` buffer.
    InOut,
}

/// Record returned by [`SlabReader::read_at`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SlabRecord<'b> {
    pub oid: Oid,
    pub kind: ObjectKind,
    pub codec: SlabCodec,
    pub payload: SlabPayload<'b>,
}

/// Zero-copy reader over a mapped `BGOB` v1 slab.
#[derive(Clone, Copy)]
pub struct SlabReader<'b> {
    bytes: &'b [u8],
}

impl<'b> SlabReader<'b> {
    pub fn parse(bytes: &'b [u8]) -> Result<SlabReader<'b>, GitError> {
        verify_header(bytes, SLAB_HEADER_LEN, BGOB_MAGIC, 1, GitFile::Slab)?;
        if bytes.get(8..SLAB_HEADER_LEN) != Some(&[0; 8]) {
            return Err(GitError { file: GitFile::Slab, at: 8, kind: ErrorKind::Malformed });
        }
        Ok(SlabReader { bytes })
    }

    pub fn len(&self) -> usize {
        self.bytes.len()
    }

    /// Reads the record at `offset` using production checks (`NoPlant`).
    pub fn read_at<'a>(
        &self,
        offset: u64,
        max_bytes: usize,
        alloc: Alloc<'a>,
        out: &mut cap::Vec<u8>,
    ) -> Result<SlabRecord<'b>, GitError> {
        self.read_at_planted(offset, max_bytes, alloc, out, NoPlant)
    }

    /// Reads the record at `offset`, allowing a planted bug in DST oracle controls.
    pub fn read_at_planted<'a, P: Planted<GitEnginePlant>>(
        &self,
        offset: u64,
        max_bytes: usize,
        alloc: Alloc<'a>,
        out: &mut cap::Vec<u8>,
        plant: P,
    ) -> Result<SlabRecord<'b>, GitError> {
        let rec = RecordHeader::parse(self.bytes, offset, RECORD_HEADER_LEN, GitFile::Slab)?;
        let (codec, payload, _) = rec.decode(
            max_bytes, GitEnginePlant::SkipSlabCrcCheck, plant, alloc, |decoded| {
                out.clear();
                with alloc = alloc { out.extend_from_slice(decoded); }
            },
        )?;
        Ok(SlabRecord { oid: rec.oid()?, kind: rec.kind, codec, payload })
    }

    /// Reads the record at `offset` directly into `out` (always populated regardless of codec).
    pub fn read_into<'a>(
        &self,
        offset: u64,
        max_bytes: usize,
        alloc: Alloc<'a>,
        out: &mut cap::Vec<u8>,
    ) -> Result<(Oid, ObjectKind), GitError> {
        out.clear();
        let rec = self.read_at(offset, max_bytes, alloc, out)?;
        if let SlabPayload::Borrowed(slice) = rec.payload {
            with alloc = alloc { out.extend_from_slice(slice); }
        }
        Ok((rec.oid, rec.kind))
    }

    /// Advances an iterator cursor through all `(offset, oid, kind, raw_len)` records in the slab.
    pub fn scan_headers<'a>(
        &self,
        slab_id: u16,
        out: &mut Scratch<'a, SlabIndexEntry>,
    ) -> Result<(), GitError> {
        let original_len = out.len();
        let mut pos = SLAB_HEADER_LEN;
        while pos < self.bytes.len() {
            if out.len() - original_len >= MAX_ROWS {
                out.truncate(original_len);
                return Err(GitError { file: GitFile::Slab, at: crate::offset(pos), kind: ErrorKind::BudgetExceeded });
            }
            let offset = crate::offset(pos);
            let result = RecordHeader::parse(self.bytes, offset, RECORD_HEADER_LEN, GitFile::Slab)
                .and_then(|rec| {
                    let (_, _, next) = rec.decode(
                        MAX_OBJECT_BYTES, GitEnginePlant::SkipSlabCrcCheck, NoPlant, out.alloc(), |_| {},
                    )?;
                    Ok((SlabIndexEntry { oid: rec.oid()?, slab_id, offset, raw_len: rec.raw_len }, next))
                });
            match result {
                Ok((entry, next)) => {
                    out.push_in(entry);
                    pos = next;
                }
                Err(error) => {
                    out.truncate(original_len);
                    return Err(error);
                }
            }
        }
        Ok(())
    }
}

// Scans and reads use the same framing, checksum and content identity checks.
pub(crate) struct RecordHeader<'b> {
    bytes: &'b [u8],
    pub(crate) hdr: &'b [u8],
    file: GitFile,
    pos: usize,
    pub(crate) kind: ObjectKind,
    pub(crate) raw_len: u32,
    pub(crate) stored_len: u32,
}

impl<'b> RecordHeader<'b> {
    pub(crate) fn parse(
        bytes: &'b [u8],
        offset: u64,
        len: usize,
        file: GitFile,
    ) -> Result<Self, GitError> {
        let error = GitError { file, at: offset, kind: ErrorKind::Malformed };
        let pos: usize = crate::narrow(offset, error)?;
        if len != RECORD_HEADER_LEN && len != crate::wal::RECORD_V2_HEADER_LEN {
            return Err(error);
        }
        let standalone = len == crate::wal::RECORD_V2_HEADER_LEN && pos == 0;
        if (!standalone && pos < SLAB_HEADER_LEN) || pos % 8 != 0
            || len > bytes.len().saturating_sub(pos)
        {
            return Err(error);
        }
        let hdr = bytes.get(pos..pos + len).ok_or(error)?;
        let tail = len - RECORD_TAIL;
        let kind = hdr.get(tail).copied().and_then(kind_from_u8).ok_or(GitError { at: offset + crate::offset(tail), ..error })?;
        let flags = u16_le(hdr, tail + 2);
        let expected = if len == RECORD_HEADER_LEN { 0 } else { crate::wal::RECORD_V2_FLAG_HAS_GIT_SHA1 };
        if flags != expected {
            return Err(GitError { at: offset + crate::offset(tail) + 2, ..error });
        }
        Ok(Self {
            bytes, hdr, file, pos, kind,
            raw_len: u32_le(hdr, tail + 4),
            stored_len: u32_le(hdr, tail + 8),
        })
    }

    fn oid(&self) -> Result<Oid, GitError> {
        crate::read_array(self.hdr).map(Oid)
            .ok_or_else(|| self.error(0, ErrorKind::Malformed))
    }

    fn error(&self, relative: usize, kind: ErrorKind) -> GitError {
        GitError { file: self.file, at: crate::offset(self.pos + relative), kind }
    }

    pub(crate) fn codec(&self) -> Result<SlabCodec, GitError> {
        let at = self.hdr.len() - RECORD_TAIL + 1;
        self.hdr.get(at).copied().and_then(SlabCodec::from_u8).ok_or(self.error(at, ErrorKind::Malformed))
    }

    fn end(&self, overflow_at: usize) -> Result<usize, GitError> {
        (self.pos + self.hdr.len())
            .checked_add(crate::index32(self.stored_len))
            .ok_or(self.error(overflow_at, ErrorKind::Malformed))
    }

    fn next(&self, end: usize) -> Result<usize, GitError> {
        if end > self.bytes.len() {
            return Err(self.error(0, ErrorKind::Malformed));
        }
        let next = align8(end).ok_or_else(|| self.error(0, ErrorKind::Malformed))?;
        let padding = self.bytes.get(end..next).ok_or_else(|| self.error(0, ErrorKind::Malformed))?;
        if padding.iter().any(|&b| b != 0) {
            return Err(self.error(0, ErrorKind::Malformed));
        }
        Ok(next)
    }

    pub(crate) fn payload(&self) -> Result<&'b [u8], GitError> {
        let end = self.end(self.hdr.len() - 8)?;
        self.bytes.get(self.pos + self.hdr.len()..end)
            .ok_or_else(|| self.error(0, ErrorKind::Malformed))
    }

    pub(crate) fn verify_crc(&self, payload: &[u8]) -> Result<(), GitError> {
        let at = self.hdr.len() - 4;
        let header = self.hdr.get(..at).ok_or_else(|| self.error(at, ErrorKind::Malformed))?;
        if record_crc(header, payload) != u32_le(self.hdr, at) {
            return Err(self.error(at, ErrorKind::ChecksumMismatch));
        }
        Ok(())
    }

    pub(crate) fn decode<P: Planted<GitEnginePlant>>(
        &self,
        max_bytes: usize,
        skip_crc: GitEnginePlant,
        plant: P,
        alloc: Alloc<'_>,
        mut write: impl FnMut(&[u8]),
    ) -> Result<(SlabCodec, SlabPayload<'b>, usize), GitError> {
        let codec = self.codec()?;
        if crate::index32(self.raw_len) > max_bytes.min(MAX_OBJECT_BYTES)
            || crate::index32(self.stored_len) > MAX_OBJECT_BYTES
        {
            return Err(self.error(self.hdr.len() - 12, ErrorKind::BudgetExceeded));
        }
        let payload = self.payload()?;
        if !plant.has(skip_crc) {
            self.verify_crc(payload)?;
        }
        let next = self.next(self.pos + self.hdr.len() + payload.len())?;
        let verify = |body: &[u8]| -> Result<(), GitError> {
            let matches = if self.hdr.len() == RECORD_HEADER_LEN {
                oid_of(self.kind, body) == self.oid()?
            } else {
                let id = crate::merkle::canonical_id(self.kind, body)?;
                self.hdr.starts_with(&id.b3.0) && self.hdr.get(32..52) == Some(&id.sha1.0)
            };
            if !matches {
                return Err(self.error(0, ErrorKind::ChecksumMismatch));
            }
            Ok(())
        };
        let decoded = match codec {
            SlabCodec::Raw => {
                if payload.len() != crate::index32(self.raw_len) {
                    return Err(self.error(0, ErrorKind::Malformed));
                }
                verify(payload)?;
                SlabPayload::Borrowed(payload)
            }
            SlabCodec::Zstd => {
                if !payload.starts_with(&[0x28, 0xb5, 0x2f, 0xfd]) {
                    return Err(self.error(0, ErrorKind::Compression));
                }
                let limits = ZstdLimits {
                    most_output_bytes: crate::index32(self.raw_len),
                    most_window_bytes: 8 << 20,
                    most_frames: 1,
                };
                let dec = decompress_in(payload, limits, alloc)
                    .map_err(|error| self.error(self.hdr.len(), codec_error(error)))?;
                if dec.len() != crate::index32(self.raw_len) {
                    return Err(self.error(0, ErrorKind::Malformed));
                }
                verify(&dec)?;
                write(&dec);
                SlabPayload::InOut
            }
        };
        Ok((codec, decoded, next))
    }
}

/// Location of an object returned by [`SlabIndex::lookup`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SlabLoc {
    pub slab_id: u16,
    pub offset: u64,
    pub raw_len: u32,
}

const BGIX_HEADER_LEN: usize = 16;
const BGIX_FANOUT_LEN: usize = 256 * 4;
const BGIX_OIDS_OFF: usize = BGIX_HEADER_LEN + BGIX_FANOUT_LEN;

pub(crate) fn verify_header(
    bytes: &[u8],
    min_len: usize,
    magic: &[u8; 4],
    expected_version: u32,
    file: GitFile,
) -> Result<(), GitError> {
    if bytes.len() < min_len || !bytes.starts_with(magic) {
        return Err(GitError { file, at: 0, kind: ErrorKind::Malformed });
    }
    let version = u32_le(bytes, 4);
    if version != expected_version {
        return Err(GitError { file, at: 4, kind: ErrorKind::UnsupportedVersion(version) });
    }
    Ok(())
}

pub(crate) fn verify_crc(bytes: &[u8], file: GitFile) -> Result<(), GitError> {
    let malformed = GitError { file, at: 0, kind: ErrorKind::Malformed };
    let end = bytes.len().checked_sub(4).ok_or(malformed)?;
    if crc32(bytes.get(..end).ok_or(malformed)?) != u32_le(bytes, end) {
        return Err(GitError { file, at: crate::offset(end), kind: ErrorKind::ChecksumMismatch });
    }
    Ok(())
}

pub(crate) fn index_count(
    bytes: &[u8],
    min_len: usize,
    version: u32,
    most: u32,
) -> Result<u32, GitError> {
    let file = GitFile::SlabIndex;
    verify_header(bytes, min_len, BGIX_MAGIC, version, file)?;
    let count = u32_le(bytes, 8);
    let most = most.min(crate::Limits::SHIPPED.most_index_entries);
    if count > most {
        return Err(GitError { file, at: 8, kind: ErrorKind::TooManyEntries { count, most } });
    }
    Ok(count)
}

pub(crate) fn verify_fanout(bytes: &[u8], fanout_off: usize, count: u32) -> Result<(), GitError> {
    if bytes.len().saturating_sub(fanout_off) < BGIX_FANOUT_LEN {
        return Err(GitError { file: GitFile::SlabIndex, at: crate::offset(fanout_off), kind: ErrorKind::Malformed });
    }
    let mut prev = 0u32;
    for b in 0..256usize {
        let cur = u32_be(bytes, fanout_off + b * 4);
        if cur < prev || cur > count {
            return Err(GitError {
                file: GitFile::SlabIndex,
                at: crate::offset(fanout_off + b * 4),
                kind: ErrorKind::Malformed,
            });
        }
        prev = cur;
    }
    if prev != count {
        return Err(GitError {
            file: GitFile::SlabIndex,
            at: crate::offset(fanout_off + 255 * 4),
            kind: ErrorKind::Malformed,
        });
    }
    Ok(())
}

pub(crate) fn lookup_key(bytes: &[u8], fanout: usize, keys: usize, key: &[u8]) -> Option<u32> {
    let first = usize::from(*key.first()?);
    if bytes.len().saturating_sub(fanout) < BGIX_FANOUT_LEN {
        return None;
    }
    let mut lo = if first == 0 { 0 } else { u32_be(bytes, fanout + (first - 1) * 4) };
    let mut hi = u32_be(bytes, fanout + first * 4);
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let start = keys.checked_add(crate::index32(mid).checked_mul(key.len())?)?;
        match bytes.get(start..start.checked_add(key.len())?)?.cmp(key) {
            core::cmp::Ordering::Less => lo = mid + 1,
            core::cmp::Ordering::Greater => hi = mid,
            core::cmp::Ordering::Equal => return Some(mid),
        }
    }
    None
}

/// Encodes a sorted `BGIX` v1 binary fanout index from `entries` (deduplicating identical OIDs).
pub fn encode_slab_index(
    entries: &[SlabIndexEntry],
    out: &mut Scratch<'_, u8>,
) -> Result<u32, GitError> {
    with alloc = out.alloc() {
        encode_slab_index_into(entries, out)
    }
}

fn encode_slab_index_into(
    entries: &[SlabIndexEntry],
    out: &mut cap::Vec<u8>,
) -> Result<u32, GitError> using alloc: Alloc<'_> {
    out.clear();
    if entries.len() > MAX_ROWS {
        return Err(GitError { file: GitFile::SlabIndex, at: 8, kind: ErrorKind::BudgetExceeded });
    }
    let mut order = Scratch::with_capacity(entries.len());
    order.extend_from_iter(0..entries.len());
    order.sort_unstable_by_key(|&i| (entries.get(i).map(|entry| entry.oid), i));
    // Deduplicate keeping the first occurrence of each OID.
    let mut unique: Scratch<'_, SlabIndexEntry> = Scratch::with_capacity(order.len());
    for &i in order.iter() {
        let e = *entries.get(i).ok_or(GitError {
            file: GitFile::SlabIndex, at: crate::offset(i), kind: ErrorKind::Malformed,
        })?;
        if e.offset < crate::offset(SLAB_HEADER_LEN) || e.offset >= 1u64 << 48 || e.offset % 8 != 0 {
            return Err(GitError { file: GitFile::SlabIndex, at: e.offset, kind: ErrorKind::Malformed });
        }
        if crate::index32(e.raw_len) > MAX_OBJECT_BYTES {
            return Err(GitError { file: GitFile::SlabIndex, at: e.offset, kind: ErrorKind::BudgetExceeded });
        }
        if let Some(prev) = unique.last() {
            if prev.oid == e.oid {
                if prev.raw_len != e.raw_len {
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

    out.extend_from_slice(BGIX_MAGIC);
    out.extend_from_slice(&1u32.to_le_bytes());
    out.extend_from_slice(&count.to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());

    // 256-entry big-endian fanout table.
    let mut running = 0u32;
    let mut idx = 0usize;
    for byte in 0..256usize {
        while let Some(entry) = unique.get(idx) {
            let [first, ..] = entry.oid.0;
            if usize::from(first) > byte {
                break;
            }
            running += 1;
            idx += 1;
        }
        out.extend_from_slice(&running.to_be_bytes());
    }

    for e in unique.iter() {
        out.extend_from_slice(&e.oid.0);
    }
    for e in unique.iter() {
        let packed = (u64::from(e.slab_id) << 48) | e.offset;
        out.extend_from_slice(&packed.to_le_bytes());
    }
    for e in unique.iter() {
        out.extend_from_slice(&e.raw_len.to_le_bytes());
    }

    let trailer = crc32(out);
    out.extend_from_slice(&trailer.to_le_bytes());
    Ok(count)
}

/// A detached proof must identify the exact contents, even after the original borrow ends.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct VerifiedIndex {
    len: usize,
    count: u32,
    digest: crate::merkle::B3Id,
}

/// Zero-copy `BGIX` v1 binary index reader over mmap'd bytes.
#[derive(Clone, Copy)]
pub struct SlabIndex<'b> {
    bytes: &'b [u8],
    count: u32,
    digest: crate::merkle::B3Id,
}

impl<'b> SlabIndex<'b> {
    /// Every public constructor can mint a proof, so all must validate the entire index.
    pub fn parse_header_fast(bytes: &'b [u8], max_entries: u32) -> Result<SlabIndex<'b>, GitError> {
        Self::parse(bytes, max_entries)
    }

    pub fn parse(bytes: &'b [u8], max_entries: u32) -> Result<SlabIndex<'b>, GitError> {
        let count = index_count(bytes, BGIX_OIDS_OFF + 4, 1, max_entries)?;
        let expected = crate::offset(BGIX_OIDS_OFF) + u64::from(count) * 32 + 4;
        if crate::offset(bytes.len()) != expected || u32_le(bytes, 12) != 0 {
            return Err(GitError { file: GitFile::SlabIndex, at: 0, kind: ErrorKind::Malformed });
        }
        verify_fanout(bytes, BGIX_HEADER_LEN, count)?;
        verify_crc(bytes, GitFile::SlabIndex)?;
        let idx = SlabIndex { bytes, count, digest: crate::merkle::file_b3(bytes) };
        let mut i = 0u32;
        for bucket in 0..256usize {
            let end = u32_be(bytes, BGIX_HEADER_LEN + bucket * 4);
            while i < end {
                let key = idx.oid_at(i);
                let loc = idx.loc_at(i);
                if key.first().copied().map(usize::from) != Some(bucket) || (i > 0 && idx.oid_at(i - 1) >= key)
                    || loc.offset < crate::offset(SLAB_HEADER_LEN) || loc.offset % 8 != 0
                    || crate::index32(loc.raw_len) > MAX_OBJECT_BYTES
                {
                    return Err(GitError {
                        file: GitFile::SlabIndex,
                        at: crate::offset(BGIX_OIDS_OFF) + u64::from(i) * 20,
                        kind: ErrorKind::Malformed,
                    });
                }
                i += 1;
            }
        }
        Ok(idx)
    }

    /// Mints a [`VerifiedIndex`] proof from this already-verified [`SlabIndex`].
    #[inline]
    pub const fn proof(&self) -> VerifiedIndex {
        VerifiedIndex { len: self.bytes.len(), count: self.count, digest: self.digest }
    }

    /// Re-borrows only bytes matching the digest of the validated index.
    #[inline]
    pub fn from_verified(bytes: &'b [u8], proof: VerifiedIndex) -> Result<SlabIndex<'b>, GitError> {
        if bytes.len() != proof.len {
            return Err(GitError { file: GitFile::SlabIndex, at: 0, kind: ErrorKind::Malformed });
        }
        if crate::merkle::file_b3(bytes) != proof.digest {
            return Err(GitError { file: GitFile::SlabIndex, at: 0, kind: ErrorKind::ChecksumMismatch });
        }
        Ok(SlabIndex { bytes, count: proof.count, digest: proof.digest })
    }

    pub fn len(&self) -> u32 {
        self.count
    }

    /// Returns an empty slice for an out-of-range row.
    #[inline]
    pub fn oid_at(&self, idx: u32) -> &'b [u8] {
        if idx >= self.count {
            return &[];
        }
        let start = BGIX_OIDS_OFF + crate::index32(idx) * 20;
        self.bytes.get(start..start + 20).unwrap_or_default()
    }

    /// An out-of-range row has offset zero, inside the reserved slab header.
    #[inline]
    pub fn loc_at(&self, idx: u32) -> SlabLoc {
        if idx >= self.count {
            return SlabLoc { slab_id: 0, offset: 0, raw_len: 0 };
        }
        let locs_off = BGIX_OIDS_OFF + crate::index32(self.count) * 20;
        let lens_off = locs_off + crate::index32(self.count) * 8;
        let packed = u64_le(self.bytes, locs_off + crate::index32(idx) * 8);
        let raw_len = u32_le(self.bytes, lens_off + crate::index32(idx) * 4);
        let [hi, lo, ..] = packed.to_be_bytes();
        SlabLoc {
            slab_id: u16::from_be_bytes([hi, lo]),
            offset: packed & 0x0000_FFFF_FFFF_FFFF,
            raw_len,
        }
    }

    /// O(log N) lookup by OID using the 256-entry fanout table, zero allocations.
    pub fn lookup(&self, oid: &Oid) -> Option<SlabLoc> {
        let idx = lookup_key(self.bytes, BGIX_HEADER_LEN, BGIX_OIDS_OFF, &oid.0)?;
        Some(self.loc_at(idx))
    }
}

/// Encodes `HEAD` and a list of refs into a single atomic `BGRF` v1 binary reftable.
pub fn encode_reftable(
    head: Option<&RefTarget<'_>>,
    refs: &[RefEntry<'_>],
    out: &mut Scratch<'_, u8>,
) -> Result<(), GitError> {
    with alloc = out.alloc() {
        encode_reftable_into(head, refs, out)
    }
}

fn encode_reftable_into(
    head: Option<&RefTarget<'_>>,
    refs: &[RefEntry<'_>],
    out: &mut cap::Vec<u8>,
) -> Result<(), GitError> using alloc: Alloc<'_> {
    out.clear();
    if refs.len() > MAX_ROWS {
        return Err(GitError { file: GitFile::RefTable, at: 8, kind: ErrorKind::BudgetExceeded });
    }
    let mut order = Scratch::with_capacity(refs.len());
    order.extend_from_iter(refs.iter().enumerate());
    order.sort_unstable_by(|(a, left), (b, right)| {
        left.name.as_str().cmp(right.name.as_str()).then_with(|| a.cmp(b))
    });
    let bad = |at| GitError { file: GitFile::RefTable, at, kind: ErrorKind::Malformed };
    if head.is_some_and(|target| !target.valid()) {
        return Err(bad(12));
    }
    let mut previous = None;
    for &(idx, entry) in order.iter() {
        if !valid_ref_name(entry.name.as_bytes()) || !entry.target.valid()
            || previous == Some(entry.name.as_str()) || entry.peeled == Some(crate::storage::ZERO_OID)
        {
            return Err(bad(crate::offset(idx)));
        }
        previous = Some(entry.name.as_str());
    }

    let count: u32 = crate::narrow(order.len(), GitError {
        file: GitFile::RefTable,
        at: 0,
        kind: ErrorKind::BudgetExceeded,
    })?;
    out.extend_from_slice(BGRF_MAGIC);
    out.extend_from_slice(&2u32.to_le_bytes());
    out.extend_from_slice(&count.to_le_bytes());

    match head {
        None => {
            out.extend_from_slice(&[0, 0, 0, 0]);
            out.extend_from_slice(&0u32.to_le_bytes());
        }
        Some(RefTarget::Direct(oid)) => {
            out.extend_from_slice(&[1, 0, 0, 0]);
            out.extend_from_slice(&20u32.to_le_bytes());
            out.extend_from_slice(&oid.0);
        }
        Some(RefTarget::Symbolic(s)) => {
            let bytes = s.as_str().as_bytes();
            let len: u32 = crate::narrow(bytes.len(), GitError {
                file: GitFile::RefTable,
                at: 16,
                kind: ErrorKind::BudgetExceeded,
            })?;
            out.extend_from_slice(&[2, 0, 0, 0]);
            out.extend_from_slice(&len.to_le_bytes());
            out.extend_from_slice(bytes);
        }
    }

    let mut offsets = Scratch::with_capacity(order.len());
    for &(_, r) in order.iter() {
        let entry_off: u32 = crate::narrow(out.len(), GitError {
            file: GitFile::RefTable,
            at: crate::offset(out.len()),
            kind: ErrorKind::BudgetExceeded,
        })?;
        offsets.push(entry_off);

        let name_b = r.name.as_str().as_bytes();
        let name_len: u16 = crate::narrow(name_b.len(), GitError {
            file: GitFile::RefTable,
            at: crate::offset(out.len()),
            kind: ErrorKind::BudgetExceeded,
        })?;
        let (kind_b, target_b): (u8, &[u8]) = match &r.target {
            RefTarget::Direct(oid) => (1, &oid.0),
            RefTarget::Symbolic(s) => (2, s.as_str().as_bytes()),
        };
        let target_len: u16 = crate::narrow(target_b.len(), GitError {
            file: GitFile::RefTable,
            at: crate::offset(out.len()),
            kind: ErrorKind::BudgetExceeded,
        })?;
        // Include this row, the entire offset table, and the CRC trailer.
        let extra = 6 + name_b.len() + target_b.len() + if r.peeled.is_some() { 20 } else { 0 };
        if out.len() + extra + order.len() * 4 + 4 > MAX_OBJECT_BYTES {
            return Err(GitError { file: GitFile::RefTable, at: crate::offset(out.len()), kind: ErrorKind::BudgetExceeded });
        }
        out.extend_from_slice(&name_len.to_le_bytes());
        out.push(kind_b);
        out.push(u8::from(r.peeled.is_some()));
        out.extend_from_slice(&target_len.to_le_bytes());
        out.extend_from_slice(name_b);
        out.extend_from_slice(target_b);
        if let Some(peeled) = r.peeled {
            out.extend_from_slice(&peeled.0);
        }
    }

    // BGRF v2 trailing O(log R) binary-search offset table (`[u32; count]`) right before CRC-32.
    for off in offsets.iter() {
        out.extend_from_slice(&off.to_le_bytes());
    }

    let crc = crc32(out);
    out.extend_from_slice(&crc.to_le_bytes());
    Ok(())
}

/// Zero-copy borrowed ref target read directly from an mmap'd `BGRF` reftable.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BorrowedRefTarget<'b> {
    Direct(Oid),
    Symbolic(&'b str),
}

/// Zero-copy borrowed ref entry read directly from an mmap'd `BGRF` reftable.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct BorrowedRefEntry<'b> {
    pub name: &'b str,
    pub target: BorrowedRefTarget<'b>,
    pub peeled: Option<Oid>,
}

/// Zero-copy view over a `BGRF` v1 or v2 binary reftable.
///
/// Opening verifies all entries without allocation. Lookups on v2 use O(log R) binary search.
#[derive(Clone, Copy, Debug)]
pub struct RefTableView<'b> {
    bytes: &'b [u8],
    version: u32,
    count: u32,
    head_kind: u8,
    head_len: usize,
    entries_start: usize,
    entries_end: usize,
    offsets_start: usize,
}

impl<'b> RefTableView<'b> {
    /// Verify the CRC, offset table, entry ordering and exact framing before exposing any ref.
    pub fn parse_fast(bytes: &'b [u8], max_refs: u32) -> Result<RefTableView<'b>, GitError> {
        if bytes.len() < 24 || !bytes.starts_with(BGRF_MAGIC) {
            return Err(GitError { file: GitFile::RefTable, at: 0, kind: ErrorKind::Malformed });
        }
        let version = u32_le(bytes, 4);
        if version != 1 && version != 2 {
            return Err(GitError {
                file: GitFile::RefTable,
                at: 4,
                kind: ErrorKind::UnsupportedVersion(version),
            });
        }
        let count = u32_le(bytes, 8);
        if bytes.len() > MAX_OBJECT_BYTES {
            return Err(GitError { file: GitFile::RefTable, at: 0, kind: ErrorKind::BudgetExceeded });
        }
        let max_refs = max_refs.min(crate::Limits::SHIPPED.most_index_entries);
        if count > max_refs {
            return Err(GitError {
                file: GitFile::RefTable,
                at: 8,
                kind: ErrorKind::TooManyEntries { count, most: max_refs },
            });
        }
        let head_kind = *bytes.get(12).ok_or(GitError {
            file: GitFile::RefTable, at: 12, kind: ErrorKind::Malformed,
        })?;
        let head_len = crate::index32(u32_le(bytes, 16));
        let body_end = bytes.len() - 4;
        let entries_start = 20usize.checked_add(head_len).ok_or(GitError {
            file: GitFile::RefTable,
            at: 16,
            kind: ErrorKind::Malformed,
        })?;
        let offset_table_bytes = if version == 2 {
            crate::index32(count).checked_mul(4).ok_or(GitError {
                file: GitFile::RefTable,
                at: 8,
                kind: ErrorKind::Malformed,
            })?
        } else {
            0
        };
        if entries_start > body_end || offset_table_bytes > body_end - entries_start {
            return Err(GitError {
                file: GitFile::RefTable,
                at: 20,
                kind: ErrorKind::Malformed,
            });
        }
        let entries_end = body_end - offset_table_bytes;
        let offsets_start = entries_end;
        verify_crc(bytes, GitFile::RefTable)?;
        let view = RefTableView {
            bytes,
            version,
            count,
            head_kind,
            head_len,
            entries_start,
            entries_end,
            offsets_start,
        };
        let bad = |at: usize| GitError {
            file: GitFile::RefTable, at: crate::offset(at), kind: ErrorKind::Malformed,
        };
        if bytes.get(13..16) != Some(&[0; 3]) || (head_kind == 0 && head_len != 0) {
            return Err(bad(12));
        }
        if let Some(BorrowedRefTarget::Symbolic(target)) = view.head()? {
            if !valid_ref_name(target.as_bytes()) {
                return Err(bad(20));
            }
        }
        let mut pos = entries_start;
        let mut previous = None;
        for idx in 0..count {
            if version == 2 && view.offset_of(idx) != pos {
                return Err(bad(offsets_start + crate::index32(idx) * 4));
            }
            let (entry, next) = view.entry_at_offset(pos)?;
            if previous.is_some_and(|name: &str| name >= entry.name) {
                return Err(bad(pos));
            }
            previous = Some(entry.name);
            pos = next;
        }
        if pos != entries_end {
            return Err(bad(pos));
        }
        Ok(view)
    }

    /// Number of refs stored in this table.
    #[inline]
    pub const fn len(&self) -> u32 {
        self.count
    }

    fn direct_oid(&self, pos: usize) -> Result<Oid, GitError> {
        self.bytes.get(pos..)
            .and_then(crate::read_array)
            .map(Oid)
            .filter(|oid| *oid != crate::storage::ZERO_OID)
            .ok_or(GitError { file: GitFile::RefTable, at: crate::offset(pos), kind: ErrorKind::Malformed })
    }

    /// Reads `HEAD` directly from the mapped header in O(1).
    pub fn head(&self) -> Result<Option<BorrowedRefTarget<'b>>, GitError> {
        let pos = 20usize;
        match self.head_kind {
            0 => Ok(None),
            1 => {
                if self.head_len != 20 {
                    return Err(GitError {
                        file: GitFile::RefTable,
                        at: crate::offset(pos),
                        kind: ErrorKind::Malformed,
                    });
                }
                let oid = self.direct_oid(pos)?;
                Ok(Some(BorrowedRefTarget::Direct(oid)))
            }
            2 => {
                let bad = GitError { file: GitFile::RefTable, at: crate::offset(pos), kind: ErrorKind::Malformed };
                let bytes = self.bytes.get(pos..self.entries_start).ok_or(bad)?;
                let s = core::str::from_utf8(bytes).map_err(|error| GitError {
                    at: bad.at + crate::offset(error.valid_up_to()), ..bad
                })?;
                Ok(Some(BorrowedRefTarget::Symbolic(s)))
            }
            _ => Err(GitError { file: GitFile::RefTable, at: 12, kind: ErrorKind::Malformed }),
        }
    }

    fn entry_at_offset(&self, pos: usize) -> Result<(BorrowedRefEntry<'b>, usize), GitError> {
        let name = self.name_at_offset(pos)?;
        let [kind_b, has_peeled, lo, hi] = self.bytes.get(pos + 2..).and_then(crate::read_array::<4>)
            .ok_or(GitError { file: GitFile::RefTable, at: crate::offset(pos), kind: ErrorKind::Malformed })?;
        let target_len = usize::from(u16::from_le_bytes([lo, hi]));
        let mut cur = pos + 6;
        let extra_peeled = if has_peeled != 0 { 20 } else { 0 };
        if !valid_ref_name(name.as_bytes()) || has_peeled > 1
            || name.len() + target_len + extra_peeled > self.entries_end - cur
        {
            return Err(GitError {
                file: GitFile::RefTable,
                at: crate::offset(cur),
                kind: ErrorKind::Malformed,
            });
        }
        cur += name.len();
        let target = match kind_b {
            1 => {
                if target_len != 20 {
                    return Err(GitError {
                        file: GitFile::RefTable,
                        at: crate::offset(cur),
                        kind: ErrorKind::Malformed,
                    });
                }
                let oid = self.direct_oid(cur)?;
                BorrowedRefTarget::Direct(oid)
            }
            2 => {
                let bad = GitError { file: GitFile::RefTable, at: crate::offset(cur), kind: ErrorKind::Malformed };
                let bytes = self.bytes.get(cur..cur + target_len).ok_or(bad)?;
                let s = core::str::from_utf8(bytes).map_err(|error| GitError {
                    at: bad.at + crate::offset(error.valid_up_to()), ..bad
                })?;
                if !valid_ref_name(s.as_bytes()) {
                    return Err(GitError { file: GitFile::RefTable, at: crate::offset(cur), kind: ErrorKind::Malformed });
                }
                BorrowedRefTarget::Symbolic(s)
            }
            _ => {
                return Err(GitError {
                    file: GitFile::RefTable,
                    at: crate::offset(pos + 2),
                    kind: ErrorKind::Malformed,
                });
            }
        };
        cur += target_len;
        let peeled = if has_peeled != 0 {
            let p = self.direct_oid(cur)?;
            cur += 20;
            Some(p)
        } else {
            None
        };
        Ok((BorrowedRefEntry { name, target, peeled }, cur))
    }

    #[inline]
    fn offset_of(&self, idx: u32) -> usize {
        crate::index32(u32_le(self.bytes, self.offsets_start + crate::index32(idx) * 4))
    }

    fn name_at_offset(&self, pos: usize) -> Result<&'b str, GitError> {
        if pos < self.entries_start || self.entries_end.saturating_sub(pos) < 6 {
            return Err(GitError {
                file: GitFile::RefTable,
                at: crate::offset(pos),
                kind: ErrorKind::Malformed,
            });
        }
        let name_len = usize::from(u16_le(self.bytes, pos));
        let start = pos + 6;
        let bad = GitError { file: GitFile::RefTable, at: crate::offset(start), kind: ErrorKind::Malformed };
        let name = self.bytes.get(start..self.entries_end)
            .and_then(|remaining| remaining.get(..name_len)).ok_or(bad)?;
        core::str::from_utf8(name).map_err(|error| GitError {
            at: bad.at + crate::offset(error.valid_up_to()), ..bad
        })
    }

    /// Lower bound index for `key` using the v2 offset table (`O(log R)`).
    fn lower_bound(&self, key: &str) -> Result<u32, GitError> {
        let mut lo = 0u32;
        let mut hi = self.count;
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let name = self.name_at_offset(self.offset_of(mid))?;
            if name < key {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        Ok(lo)
    }

    /// Looks up one ref by exact name (`O(log R)` on v2, `O(R)` on v1, zero heap allocations).
    pub fn get(&self, name: &str) -> Result<Option<BorrowedRefEntry<'b>>, GitError> {
        if self.version == 2 {
            let idx = self.lower_bound(name)?;
            if idx < self.count {
                let (entry, _) = self.entry_at_offset(self.offset_of(idx))?;
                if entry.name == name {
                    return Ok(Some(entry));
                }
            }
            return Ok(None);
        }
        let mut pos = self.entries_start;
        for _ in 0..self.count {
            let (entry, next) = self.entry_at_offset(pos)?;
            if entry.name == name {
                return Ok(Some(entry));
            }
            if entry.name > name {
                break;
            }
            pos = next;
        }
        Ok(None)
    }

    /// Resolves `"HEAD"` or any ref name to its final direct [`Oid`] (`O(log R)` on v2, zero allocs).
    pub fn resolve(&self, name: &str) -> Result<Option<Oid>, GitError> {
        crate::storage::resolve_symbolic(name, GitFile::RefTable, |cur| {
            if cur == "HEAD" {
                self.head()
            } else {
                Ok(self.get(cur)?.map(|e| e.target))
            }
        })
    }

    /// Visits all refs starting with `prefix` (`O(log R + K)` on v2!).
    pub fn list_prefix<'a>(
        &self,
        prefix: &str,
        alloc: Alloc<'a>,
        mut emit: impl FnMut(RefEntry<'a>) -> Result<(), GitError>,
    ) -> Result<(), GitError> {
        let indexed = self.version == 2;
        let first = if indexed && !prefix.is_empty() { self.lower_bound(prefix)? } else { 0 };
        let mut pos = self.entries_start;
        for idx in first..self.count {
            if indexed {
                pos = self.offset_of(idx);
            }
            let (entry, next) = self.entry_at_offset(pos)?;
            if entry.name.starts_with(prefix) {
                let target = match entry.target {
                    BorrowedRefTarget::Direct(o) => RefTarget::Direct(o),
                    BorrowedRefTarget::Symbolic(s) => RefTarget::Symbolic(Text::from_str_in(s, alloc)),
                };
                emit(RefEntry {
                    name: Text::from_str_in(entry.name, alloc),
                    target,
                    peeled: entry.peeled,
                })?;
            } else if indexed || (!prefix.is_empty() && entry.name > prefix) {
                break;
            }
            pos = next;
        }
        Ok(())
    }
}

/// Decoded single-file `BGRF` v1/v2 reftable.
pub struct DecodedRefTable<'a> {
    pub head: Option<RefTarget<'a>>,
    pub refs: Scratch<'a, RefEntry<'a>>,
}

/// Parses and CRC-verifies a `BGRF` v1 or v2 binary reftable.
pub fn decode_reftable<'a>(
    bytes: &[u8],
    max_refs: u32,
    alloc: Alloc<'a>,
) -> Result<DecodedRefTable<'a>, GitError> {
    let view = RefTableView::parse_fast(bytes, max_refs)?;
    let head = view.head()?.map(|t| match t {
        BorrowedRefTarget::Direct(o) => RefTarget::Direct(o),
        BorrowedRefTarget::Symbolic(s) => RefTarget::Symbolic(Text::from_str_in(s, alloc)),
    });
    let mut refs = Scratch::new_in(alloc);
    with alloc = alloc {
        refs.try_reserve(crate::index32(view.len())).map_err(|error| match error {
            AllocFailure::CapacityOverflow { .. } | AllocFailure::Refused { .. } => GitError {
                file: GitFile::RefTable, at: 8, kind: ErrorKind::BudgetExceeded,
            },
        })?;
    }
    view.list_prefix("", alloc, |entry| {
        refs.push_in(entry);
        Ok(())
    })?;
    Ok(DecodedRefTable { head, refs })
}

/// One commit's metadata fed into [`encode_commit_graph`].
pub struct GraphCommitInput<'a> {
    pub oid: Oid,
    pub tree: Oid,
    pub commit_time: u64,
    pub parents: Scratch<'a, Oid>,
}

const PARENT_NONE: u32 = 0x7000_0000;
const EDGE_MASK: u32 = 0x8000_0000;

/// Writes a standard Git `CGPH` v1 binary commit-graph (`OIDF`, `OIDL`, `CDAT`, optional `EDGE`,
/// trailing SHA-1 checksum) with exact topological generation numbers (`gen >= 1`).
///
/// Directly readable by both [`crate::commit_graph::CommitGraphLayer::parse`] and standard `git`.
pub fn encode_commit_graph(
    commits: &[GraphCommitInput<'_>],
    out: &mut Scratch<'_, u8>,
) -> Result<u32, GitError> {
    with alloc = out.alloc() {
        encode_commit_graph_into(
            commits.len(),
            |index| commits.get(index).map(|commit| GraphCommit {
                oid: commit.oid,
                tree: commit.tree,
                commit_time: commit.commit_time,
                parents: &commit.parents,
            }),
            out,
        )
    }
}

#[derive(PartialEq, Eq)]
struct GraphCommit<'a> {
    oid: Oid,
    tree: Oid,
    commit_time: u64,
    parents: &'a [Oid],
}

fn encode_commit_graph_into<'a>(
    commit_count: usize,
    lookup: impl Fn(usize) -> Option<GraphCommit<'a>>,
    out: &mut cap::Vec<u8>,
) -> Result<u32, GitError> using alloc: Alloc<'_> {
    out.clear();
    if commit_count == 0 {
        return Ok(0);
    }

    let malformed = |at| GitError { file: GitFile::CommitGraph, at, kind: ErrorKind::Malformed };
    let budget = GitError { file: GitFile::CommitGraph, at: 0, kind: ErrorKind::BudgetExceeded };
    if commit_count > MAX_ROWS {
        return Err(budget);
    }
    let commit_at = |i: usize| lookup(i).ok_or_else(|| malformed(crate::offset(i)));
    // Sort indices by commit OID and deduplicate.
    let mut order = Scratch::with_capacity(commit_count);
    let mut remaining = MAX_GRAPH_PARENTS;
    for i in 0..commit_count {
        let parents = commit_at(i)?.parents.len();
        if parents > MAX_PARENTS {
            return Err(budget);
        }
        remaining = remaining.checked_sub(parents).ok_or(budget)?;
        order.push(i);
    }
    order.sort_unstable_by_key(|&i| (lookup(i).map(|commit| commit.oid), i));
    let mut unique = Scratch::with_capacity(order.len());
    for &idx in order.iter() {
        if let Some(&prev) = unique.last() {
            let previous = commit_at(prev)?;
            let current = commit_at(idx)?;
            if previous.oid == current.oid {
                if previous != current {
                    return Err(malformed(crate::offset(idx)));
                }
                continue;
            }
        }
        unique.push(idx);
    }
    let count: u32 = crate::narrow(unique.len(), budget)?;
    if count > PARENT_NONE || unique.len() > (usize::MAX >> 1) / 56 {
        return Err(budget);
    }

    let mut pos_by_oid =
        guard(Map::with_capacity_and_hasher(unique.len(), BuildKeyHasher::default()), alloc);
    for (gpos, &src_idx) in (0..count).zip(unique.iter()) {
        pos_by_oid.0.insert(commit_at(src_idx)?.oid, gpos);
    }

    // Shallow clones omit parents outside the local graph. Use the same edges
    // for cycle detection, generation numbers and the serialized parent list.
    let parent_pos = |oid: &Oid| pos_by_oid.0.get(oid).copied();
    // Only nodes on the current DFS path have the sentinel, outside Git's generation range.
    const VISITING: u32 = u32::MAX;
    let mut gens = Scratch::with_capacity(unique.len());
    for _ in 0..unique.len() {
        gens.push(0);
    }
    let mut stack = Scratch::new();
    for start in 0..count {
        if *gens.get(crate::index32(start)).ok_or_else(|| malformed(u64::from(start)))? != 0 {
            continue;
        }
        stack.push((start, false));
        while let Some((node, expanded)) = stack.pop() {
            let bad_node = malformed(u64::from(node));
            let c = commit_at(*unique.get(crate::index32(node)).ok_or(bad_node)?)?;
            if !expanded {
                let generation = gens.get_mut(crate::index32(node)).ok_or(bad_node)?;
                if *generation == VISITING {
                    return Err(malformed(u64::from(node)));
                }
                if *generation != 0 {
                    continue;
                }
                *generation = VISITING;
                stack.push((node, true));
                for p_pos in c.parents.iter().filter_map(parent_pos) {
                    let parent = *gens.get(crate::index32(p_pos)).ok_or(bad_node)?;
                    if parent == VISITING {
                        return Err(malformed(u64::from(node)));
                    }
                    if parent == 0 {
                        stack.push((p_pos, false));
                    }
                }
            } else {
                let mut max_p = 0u32;
                for p_pos in c.parents.iter().filter_map(parent_pos) {
                    max_p = max_p.max(*gens.get(crate::index32(p_pos)).ok_or(bad_node)?);
                }
                // Cap at 30-bit max (0x3FFF_FFFF) per Git commit-graph format spec.
                *gens.get_mut(crate::index32(node)).ok_or(bad_node)? = max_p.saturating_add(1).min(0x3FFF_FFFF);
            }
        }
    }

    // Build EDGE chunk if any commit has >= 3 parents.
    let mut edge_chunk = Scratch::new();
    let mut cdat_chunk = Scratch::with_capacity(unique.len() * 36);
    for (gpos, &src_idx) in unique.iter().enumerate() {
        let c = commit_at(src_idx)?;
        cdat_chunk.extend_from_slice(&c.tree.0);

        let mut p_indices = Scratch::with_capacity(c.parents.len());
        for p_pos in c.parents.iter().filter_map(parent_pos) {
            p_indices.push(p_pos);
        }
        let parents: &[u32] = &p_indices;
        let (p1, p2) = match parents {
            [] => (PARENT_NONE, PARENT_NONE),
            [first] => (*first, PARENT_NONE),
            [first, second] => (*first, *second),
            [first, rest @ ..] => {
                let edge_idx: u32 = crate::narrow(edge_chunk.len() / 4, budget)?;
                if edge_idx >= EDGE_MASK || rest.len() > ((usize::MAX >> 1) - edge_chunk.len()) / 4 {
                    return Err(budget);
                }
                for (k, &p_pos) in rest.iter().enumerate() {
                    let is_last = k + 1 == rest.len();
                    let word = if is_last { p_pos | EDGE_MASK } else { p_pos };
                    edge_chunk.extend_from_slice(&word.to_be_bytes());
                }
                (*first, edge_idx | EDGE_MASK)
            }
        };
        cdat_chunk.extend_from_slice(&p1.to_be_bytes());
        cdat_chunk.extend_from_slice(&p2.to_be_bytes());
        let generation = u64::from(*gens.get(gpos).ok_or_else(|| malformed(crate::offset(gpos)))?);
        if c.commit_time >= 1u64 << 34 {
            return Err(malformed(crate::offset(gpos)));
        }
        let gen_time = (generation << 34) | c.commit_time;
        cdat_chunk.extend_from_slice(&gen_time.to_be_bytes());
    }

    let has_edge = !edge_chunk.is_empty();
    let num_chunks: u8 = if has_edge { 4 } else { 3 };
    let header_len = 8 + (usize::from(num_chunks) + 1) * 12;
    let oidf_off = crate::offset(header_len);
    let oidl_off = oidf_off + 256 * 4;
    let cdat_off = oidl_off + u64::from(count) * 20;
    let edge_off = cdat_off + crate::offset(cdat_chunk.len());
    let end_off = edge_off + crate::offset(edge_chunk.len());
    if end_off > crate::offset(usize::MAX >> 1) - 20 {
        return Err(budget);
    }

    out.extend_from_slice(b"CGPH");
    out.push(1); // version 1
    out.push(1); // SHA-1
    out.push(num_chunks);
    out.push(0); // base graphs = 0

    // Chunk lookup table.
    out.extend_from_slice(b"OIDF");
    out.extend_from_slice(&oidf_off.to_be_bytes());
    out.extend_from_slice(b"OIDL");
    out.extend_from_slice(&oidl_off.to_be_bytes());
    out.extend_from_slice(b"CDAT");
    out.extend_from_slice(&cdat_off.to_be_bytes());
    if has_edge {
        out.extend_from_slice(b"EDGE");
        out.extend_from_slice(&edge_off.to_be_bytes());
    }
    out.extend_from_slice(&[0u8; 4]);
    out.extend_from_slice(&end_off.to_be_bytes());

    // OIDF
    let mut running = 0u32;
    let mut idx = 0usize;
    for b in 0..256usize {
        while let Some(&source) = unique.get(idx) {
            let [first, ..] = commit_at(source)?.oid.0;
            if usize::from(first) > b {
                break;
            }
            running += 1;
            idx += 1;
        }
        out.extend_from_slice(&running.to_be_bytes());
    }
    // OIDL
    for &src_idx in unique.iter() {
        out.extend_from_slice(&commit_at(src_idx)?.oid.0);
    }
    // CDAT + EDGE
    out.extend_from_slice(&cdat_chunk);
    if has_edge {
        out.extend_from_slice(&edge_chunk);
    }
    // Trailing 20-byte SHA-1 checksum.
    let digest = blaze_sha1::digest(out);
    out.extend_from_slice(&digest);
    Ok(count)
}

/// Builds a `CGPH` v1 commit-graph directly from every commit object in `store`.
pub fn build_commit_graph_from_store<'a, S: ObjectStore<'a> + ?Sized>(
    store: &S,
    out: &mut Scratch<'a, u8>,
) -> Result<u32, GitError> {
    with alloc = out.alloc() {
        build_commit_graph_from_store_into(store, out)
    }
}

fn build_commit_graph_from_store_into<'a, S: ObjectStore<'a> + ?Sized>(
    store: &S,
    out: &mut cap::Vec<u8>,
) -> Result<u32, GitError> using alloc: Alloc<'a> {
    let mut oids = Scratch::new();
    store.list_oids_into(&mut oids)?;
    let mut obj_buf = Scratch::new();
    let mut commits = Scratch::new();
    let mut remaining = MAX_GRAPH_PARENTS;
    let budget = GitError { file: GitFile::CommitGraph, at: 0, kind: ErrorKind::BudgetExceeded };
    for &oid in oids.iter() {
        let Some(kind) = store.read_object_into(&oid, &mut obj_buf)? else {
            return Err(GitError {
                file: GitFile::CommitGraph, at: 0, kind: ErrorKind::ObjectMissing(oid),
            });
        };
        if kind != ObjectKind::Commit {
            if oid_of(kind, &obj_buf) != oid {
                return Err(GitError {
                    file: GitFile::LooseObject(oid), at: 0, kind: ErrorKind::ChecksumMismatch,
                });
            }
            continue;
        }
        if commits.len() >= MAX_ROWS || obj_buf.len() > MAX_OBJECT_BYTES {
            return Err(budget);
        }
        let parsed = crate::objects::parse_commit(oid, &obj_buf)?;
        let mut parents = Scratch::new();
        for parent in parsed.parents() {
            if parents.len() >= MAX_PARENTS {
                return Err(budget);
            }
            remaining = remaining.checked_sub(1).ok_or(budget)?;
            parents.push(parent);
        }
        commits.push((
            oid,
            parsed.tree,
            crate::narrow(parsed.committed, GitError {
                file: GitFile::CommitObject(oid), at: 0, kind: ErrorKind::Malformed,
            })?,
            parents,
        ));
    }
    encode_commit_graph_into(
        commits.len(),
        |index| commits.get(index).map(|(oid, tree, commit_time, parents)| GraphCommit {
            oid: *oid, tree: *tree, commit_time: *commit_time, parents,
        }),
        out,
    )
}
