//! Sans-IO Git PACK v2 writer (with `OFS_DELTA` compression), `.idx` v2 generator, and
//! thin-pack-capable unpacker into any [`ObjectStore`].
//!
//! 100% wire-compatible with `git index-pack`, `git unpack-objects`, `git-upload-pack`, and
//! `git-receive-pack`, using `blaze-deflate` (zlib + CRC-32) and `blaze-sha1` with
//! zero `std` and zero third-party crates.

#![blaze::sans_io]

use core::alloc::Allocator;

use blaze_deflate::{Crc32, DeflateError, Level as DeflateLevel, ZlibEncoder};
use blaze_git_fetch::{
    Kind as ObjectKind, Oid, PackLimits, PackWhy, oid_of,
    store::{self, Base},
};
use blaze_hash::BuildKeyHasher;
use blaze_hash::cap::Map;
// ZlibEncoder, unzlib_prefix and apply_delta take allocator-generic codec buffers.
use blaze_own::{
    Alloc, Vec as CodecVec, cap::Vec,
    planted::{NoPlant, Planted},
};
use blaze_sha1::Sha1;

use crate::{
    ErrorKind, GitError, GitFile,
    guarded::{Guarded, Scratch, guard},
    merkle::{
        B3CommitInput, B3Id, B3TagInput, B3TreeBuildEntry, DualAsGitStore, DualObjectStore,
        B3TreeView, blob_dual_id, canonical_id, encode_b3_tree_into_planted, gitlink_b3,
    },
    objects::{TreeIter, parse_commit},
    plant::GitEnginePlant,
    storage::{ObjectStore, kind_to_u8, parse_tag},
};

/// Options controlling [`write_pack_from_store`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PackWriteOpts {
    /// Emit `OFS_DELTA` entries when a smaller delta exists against a recent same-kind base.
    pub use_ofs_delta: bool,
    /// Zlib compression effort (`Level::Fast` for low latency on macOS/LAN).
    pub deflate_level: DeflateLevel,
    /// Maximum objects allowed in one pack.
    pub most_objects: u32,
}

struct LastBase<'a> {
    offset: u64,
    bytes: Guarded<'a, Vec<u8>>,
}

const MAX_TREE_DEPTH: u16 = 1024;
// Upper bounds used by bgit's local disk importer, even for permissive callers.
pub(crate) const MAX_PACK: PackLimits = PackLimits {
    most_objects: 16_000_000,
    most_object: 1 << 30,
    most_total: 64 << 30,
    most_depth: 4096,
    most_cache: 128 << 20,
};

enum DeltaData<'a> {
    Cached(Guarded<'a, Vec<u8>>),
    InPack { start: usize, size: u64 },
}

struct RawEntry<'a> {
    offset: u64,
    delta: DeltaData<'a>,
    next: Option<usize>,
}

struct PendingObj<'a> {
    oid: Oid,
    kind: ObjectKind,
    body: Guarded<'a, Vec<u8>>,
    visiting: bool,
}

impl PackWriteOpts {
    pub const FAST: PackWriteOpts = PackWriteOpts {
        use_ofs_delta: true,
        deflate_level: DeflateLevel::Fast,
        most_objects: 2_000_000,
    };
}

/// Metadata for one entry written into a PACK v2 stream (used to generate `.idx` v2).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct WrittenPackEntry {
    pub oid: Oid,
    pub offset: u64,
    pub crc32: u32,
}

/// Encodes Git's variable-length pack entry header: type (3 bits) + uncompressed size.
fn pack_entry_header(type_num: u8, mut size: u64, out: &mut [u8; 10]) -> Result<&[u8], GitError> {
    let [low, ..] = size.to_le_bytes();
    let mut byte = ((type_num & 0x07) << 4) | (low & 0x0f);
    size >>= 4;
    let mut len = 0;
    while size > 0 {
        *out.get_mut(len).ok_or(pack_error(0, ErrorKind::BudgetExceeded))? = byte | 0x80;
        len += 1;
        let [low, ..] = size.to_le_bytes();
        byte = low & 0x7f;
        size >>= 7;
    }
    *out.get_mut(len).ok_or(pack_error(0, ErrorKind::BudgetExceeded))? = byte;
    out.get(..=len).ok_or(pack_error(0, ErrorKind::BudgetExceeded))
}

/// Encodes Git's `OFS_DELTA` negative offset encoding (`((back + 1) << 7) | low` in reverse).
fn ofs_back(mut back: u64, buf: &mut [u8; 10]) -> Result<&[u8], GitError> {
    for (pos, slot) in buf.iter_mut().enumerate().rev() {
        let [low, ..] = back.to_le_bytes();
        *slot = (low & 0x7f) | if pos == 9 { 0 } else { 0x80 };
        back >>= 7;
        if back == 0 {
            return buf.get(pos..).ok_or(pack_error(0, ErrorKind::BudgetExceeded));
        }
        back -= 1;
    }
    Err(pack_error(0, ErrorKind::BudgetExceeded))
}

/// Encodes a standard Git binary delta transforming `base` into `target`.
///
/// Uses a fast 16-byte block hash index over `base` so encoding runs in O(|base| + |target|)
/// time with zero recursion. Returns `false` if the resulting delta is not smaller than `target`.
pub fn encode_delta(
    base: &[u8],
    target: &[u8],
    out: &mut Vec<u8>,
) -> Result<bool, GitError> using alloc: Alloc<'_> {
    const BLOCK: usize = 16;
    if base.len() < BLOCK || target.len() < BLOCK || base.len() > (16 << 20) || target.len() > (16 << 20)
    {
        return Ok(false);
    }
    out.clear();
    // The delta's base and target sizes: unsigned LEB128 (the entry header and `OFS_DELTA`
    // above are git's own forms).
    let (base_size, base_size_len) = blaze_leb128::encode_u64(crate::offset(base.len()));
    let (target_size, target_size_len) = blaze_leb128::encode_u64(crate::offset(target.len()));
    let Some(base_prefix) = base_size.get(..base_size_len) else { return Ok(false) };
    let Some(target_prefix) = target_size.get(..target_size_len) else { return Ok(false) };
    out.try_reserve(base_size_len + target_size_len).map_err(|why| pack_alloc_error(0, why))?;
    out.extend_from_slice(base_prefix);
    out.extend_from_slice(target_prefix);

    // Index non-overlapping 16-byte chunks of `base` by a fast 64-bit fingerprint.
    let mut index = guard(Map::try_with_capacity((base.len() / BLOCK).min(65_536))
        .map_err(|why| pack_alloc_error(0, why))?, alloc);
    for (i, block) in base.chunks_exact(BLOCK).enumerate() {
        let Some(h) = hash16(block) else { return Ok(false) };
        if !index.0.contains_key(&h) {
            let Ok(offset) = u32::try_from(i * BLOCK) else { return Ok(false) };
            index.0.try_insert(h, offset).map_err(|err| pack_alloc_error(i * BLOCK, err.why))?;
        }
    }

    let mut pending_lit_start = 0usize;
    let mut pending_lit_len = 0usize;
    let mut tpos = 0usize;

    while tpos < target.len() {
        if out.len() + pending_lit_len >= target.len() {
            return Ok(false);
        }
        if let Some(block) = target.get(tpos..tpos + BLOCK) {
            let Some(h) = hash16(block) else { return Ok(false) };
            if let Some(&b_off_u32) = index.0.get(&h) {
                let Ok(mut b_off) = usize::try_from(b_off_u32) else { return Ok(false) };
                if base.get(b_off..b_off + BLOCK) == Some(block) {
                    // Extend match backwards into pending literals!
                    let mut back = 0usize;
                    while back < pending_lit_len
                        && b_off > 0
                        && tpos > 0
                        && base.get(b_off - 1) == target.get(tpos - 1)
                    {
                        b_off -= 1;
                        tpos -= 1;
                        back += 1;
                    }
                    pending_lit_len -= back;
                    if !flush_insert(target, pending_lit_start, pending_lit_len, out)? { return Ok(false); }
                    pending_lit_len = 0;

                    // Extend match forwards up to 0x10000 bytes (single copy instruction).
                    let mut mlen = BLOCK + back;
                    while mlen < 0x10000
                        && b_off + mlen < base.len()
                        && tpos + mlen < target.len()
                        && base.get(b_off + mlen) == target.get(tpos + mlen)
                    {
                        mlen += 1;
                    }
                    let Ok(offset) = u32::try_from(b_off) else { return Ok(false) };
                    let Ok(size) = u32::try_from(mlen) else { return Ok(false) };
                    out.try_reserve(8).map_err(|why| pack_alloc_error(out.len(), why))?;
                    emit_copy(offset, size, out);
                    tpos += mlen;
                    pending_lit_start = tpos;
                    continue;
                }
            }
        }
        if pending_lit_len == 0 {
            pending_lit_start = tpos;
        }
        pending_lit_len += 1;
        tpos += 1;
    }
    if !flush_insert(target, pending_lit_start, pending_lit_len, out)? { return Ok(false); }
    Ok(out.len() + 8 < target.len())
}

#[inline]
fn hash16(b: &[u8]) -> Option<u64> {
    let lo = u64::from_le_bytes(crate::read_array(b)?);
    let hi = u64::from_le_bytes(crate::read_array(b.get(8..)?)?);
    Some(lo.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ hi.rotate_left(29).wrapping_mul(0xBF58_476D_1CE4_E5B9))
}

fn flush_insert(target: &[u8], start: usize, len: usize, out: &mut Vec<u8>) -> Result<bool, GitError>
using alloc: Alloc<'_> {
    let Some(literals) = target.get(start..).and_then(|rest| rest.get(..len)) else { return Ok(false) };
    let chunks = literals.chunks(127);
    out.try_reserve(len + chunks.len()).map_err(|why| pack_alloc_error(out.len(), why))?;
    for chunk in chunks {
        let Ok(take) = u8::try_from(chunk.len()) else { return Ok(false) };
        out.push(take);
        out.extend_from_slice(chunk);
    }
    Ok(true)
}

fn emit_copy(offset: u32, size: u32, out: &mut Vec<u8>) using alloc: Alloc<'_> {
    let [a, b, c, d] = offset.to_le_bytes();
    let enc_size = if size == 0x10000 { 0 } else { size };
    let [e, f, g, _] = enc_size.to_le_bytes();
    let fields = [a, b, c, d, e, f, g];
    let mut cmd = 0x80u8;
    for (bit, &byte) in fields.iter().enumerate() {
        if byte != 0 {
            cmd |= 1 << bit;
        }
    }
    out.push(cmd);
    for byte in fields {
        if byte != 0 {
            out.push(byte);
        }
    }
}

/// One chunk of encoded PACK v2 entries produced independently on a worker thread (offsets are
/// chunk-relative and rebased by [`assemble_pack_from_chunks`]).
pub struct EncodedPackChunk<'a> {
    pub bytes: Scratch<'a, u8>,
    pub entries: Scratch<'a, WrittenPackEntry>,
}

/// Encodes an ordered slice of unique `oids` into a self-contained PACK v2 chunk (with intra-
/// chunk `OFS_DELTA` and `blaze-deflate` zlib compression) so a multi-core driver can encode
/// disjoint OID slices concurrently across all cores over a read-only mmap store and stitch them
/// deterministically via [`assemble_pack_from_chunks`].
pub fn encode_pack_chunk<'a, S: ObjectStore<'a> + ?Sized>(
    store: &S,
    oids: &[Oid],
    opts: PackWriteOpts,
    alloc: Alloc<'a>,
) -> Result<EncodedPackChunk<'a>, GitError> {
    with alloc = alloc {
        let mut out = Scratch::new();
        let entries = write_entries(store, oids, opts, &mut out, MAX_PACK.most_total)?;
        Ok(EncodedPackChunk { bytes: out, entries })
    }
}

fn pack_error(at: u64, kind: ErrorKind) -> GitError {
    GitError { file: GitFile::PackWrite, at, kind }
}

fn pack_alloc_error(at: usize, failure: blaze_own::AllocFailure) -> GitError {
    GitError::allocation(GitFile::PackWrite, at, failure)
}

fn codec_error(at: usize, why: DeflateError) -> GitError {
    match why {
        DeflateError::Finished => pack_error(crate::offset(at), ErrorKind::Compression),
        DeflateError::Alloc(failure) => pack_alloc_error(at, failure),
    }
}

fn pack_count(len: usize, most: u32) -> Result<u32, GitError> {
    let most = most.min(MAX_PACK.most_objects);
    let count = crate::narrow(len, pack_error(0, ErrorKind::BudgetExceeded))?;
    if count > most {
        return Err(pack_error(0, ErrorKind::TooManyEntries { count, most }));
    }
    Ok(count)
}

/// Assembles pre-encoded [`EncodedPackChunk`]s (produced in parallel across worker threads) into
/// one valid Git PACK v2 stream with trailing SHA-1 checksum and rebased `.idx` entry offsets.
pub fn assemble_pack_from_chunks<'a>(
    chunks: &[(&[u8], &[WrittenPackEntry])],
    most_objects: u32,
    alloc: Alloc<'a>,
    out: &mut Vec<u8>,
) -> Result<Scratch<'a, WrittenPackEntry>, GitError> {
    out.clear();
    let mut total_entries = 0usize;
    let mut total_bytes = 32usize;
    for &(bytes, entries) in chunks {
        total_entries = total_entries.checked_add(entries.len())
            .ok_or(pack_error(8, ErrorKind::BudgetExceeded))?;
        total_bytes = total_bytes.checked_add(bytes.len())
            .filter(|n| *n <= (usize::MAX >> 1) && crate::offset(*n) <= MAX_PACK.most_total)
            .ok_or(pack_error(0, ErrorKind::BudgetExceeded))?;
        if entries.len() > bytes.len() / 9 || entries.is_empty() != bytes.is_empty()
            || entries.first().is_some_and(|e| e.offset != 0)
        {
            return Err(pack_error(0, ErrorKind::Malformed));
        }
    }
    let count = pack_count(total_entries, most_objects)?;
    if total_entries > (usize::MAX >> 1) / core::mem::size_of::<WrittenPackEntry>() {
        return Err(pack_error(8, ErrorKind::BudgetExceeded));
    }
    with alloc = alloc {
        out.try_reserve(total_bytes).map_err(|failure| pack_alloc_error(0, failure))?;

        out.extend_from_slice(b"PACK");
        out.extend_from_slice(&2u32.to_be_bytes());
        out.extend_from_slice(&count.to_be_bytes());

        let mut entries = Scratch::new();
        entries.try_reserve(total_entries).map_err(|why| pack_alloc_error(0, why))?;
        let mut remaining = MAX_PACK.most_total;
        for &(chunk_bytes, chunk_entries) in chunks {
            remaining = verify_written(chunk_bytes, chunk_entries, 0, remaining, alloc)?;
            let base_off = crate::offset(out.len());
            out.extend_from_slice(chunk_bytes);
            for e in chunk_entries {
                entries.push(WrittenPackEntry {
                    oid: e.oid,
                    offset: base_off + e.offset,
                    crc32: e.crc32,
                });
            }
        }
        let trailer = blaze_sha1::digest(out);
        out.extend_from_slice(&trailer);
        Ok(entries)
    }
}

/// Writes a valid Git PACK v2 stream containing `oids` read from `store` into `out` (cleared
/// first), returning the per-entry `(oid, offset, crc32)` table for optional `.idx` v2 generation.
pub fn write_pack_from_store<'a, S: ObjectStore<'a> + ?Sized>(
    store: &S,
    oids: &[Oid],
    opts: PackWriteOpts,
    alloc: Alloc<'a>,
    out: &mut CodecVec<u8, impl Allocator>,
) -> Result<Scratch<'a, WrittenPackEntry>, GitError> {
    out.clear();
    let mut bytes = Scratch::new_in(alloc);
    let entries = write_pack_from_store_planted(store, oids, opts, alloc, &mut bytes, NoPlant)?;
    out.try_extend_from_slice(&bytes).map_err(|why| pack_alloc_error(0, why))?;
    Ok(entries)
}

pub fn write_pack_from_store_planted<'a, S: ObjectStore<'a> + ?Sized, P: Planted<GitEnginePlant>>(
    store: &S,
    oids: &[Oid],
    opts: PackWriteOpts,
    alloc: Alloc<'a>,
    out: &mut Vec<u8>,
    plant: P,
) -> Result<Scratch<'a, WrittenPackEntry>, GitError> {
    write_pack_bounded(store, oids, opts, alloc, out, plant, MAX_PACK.most_total)
}

pub(crate) fn write_pack_bounded<'a, S: ObjectStore<'a> + ?Sized, P: Planted<GitEnginePlant>>(
    store: &S,
    oids: &[Oid],
    opts: PackWriteOpts,
    alloc: Alloc<'a>,
    out: &mut Vec<u8>,
    plant: P,
    most_pack_bytes: u64,
) -> Result<Scratch<'a, WrittenPackEntry>, GitError> {
    with alloc = alloc { write_pack(store, oids, opts, out, plant, most_pack_bytes.min(MAX_PACK.most_total)) }
}

fn write_pack<'a, S: ObjectStore<'a> + ?Sized, P: Planted<GitEnginePlant>>(
    store: &S,
    oids: &[Oid],
    opts: PackWriteOpts,
    out: &mut Vec<u8>,
    plant: P,
    most_pack_bytes: u64,
) -> Result<Scratch<'a, WrittenPackEntry>, GitError> using alloc: Alloc<'a> {
    out.clear();
    let payload = most_pack_bytes.checked_sub(32).ok_or(pack_error(0, ErrorKind::BudgetExceeded))?;
    let payload_objects = u32::try_from(payload / 9).unwrap_or(u32::MAX);
    let most_objects = opts.most_objects.min(payload_objects).min(MAX_PACK.most_objects);
    // Deduplicate OIDs preserving order.
    let capacity = oids.len().min(crate::index32(most_objects)).min(65_536);
    let mut seen = guard(
        Map::try_with_capacity_and_hasher(capacity, BuildKeyHasher::default())
            .map_err(|why| pack_alloc_error(0, why))?,
        alloc,
    );
    let mut uniq = Scratch::new();
    uniq.try_reserve(capacity).map_err(|why| pack_alloc_error(0, why))?;
    for &oid in oids {
        if !seen.0.contains_key(&oid) {
            pack_count(uniq.len() + 1, most_objects)?;
            seen.0.try_insert(oid, ()).map_err(|err| pack_alloc_error(0, err.why))?;
            uniq.try_push(oid).map_err(|err| pack_alloc_error(0, err.why))?;
        }
    }
    let count = pack_count(uniq.len(), opts.most_objects)?;
    out.try_reserve(12).map_err(|why| pack_alloc_error(0, why))?;
    out.extend_from_slice(b"PACK");
    out.extend_from_slice(&2u32.to_be_bytes());
    out.extend_from_slice(&count.to_be_bytes());

    let entries = write_entries(store, &uniq, opts, out, most_pack_bytes - 20)?;
    let mut trailer = blaze_sha1::digest(out);
    if plant.has(GitEnginePlant::CorruptPackTrailer) {
        let [first, ..] = &mut trailer;
        *first ^= 0xff;
    }
    out.try_extend_from_slice(&trailer).map_err(|why| pack_alloc_error(out.len(), why))?;
    Ok(entries)
}

// Offsets include any existing header. OFS_DELTA distances are independent of it.
fn write_entries<'a, S: ObjectStore<'a> + ?Sized>(
    store: &S,
    oids: &[Oid],
    opts: PackWriteOpts,
    out: &mut Vec<u8>,
    most_bytes: u64,
) -> Result<Scratch<'a, WrittenPackEntry>, GitError> using alloc: Alloc<'a> {
    pack_count(oids.len(), opts.most_objects)?;
    let mut entries = Scratch::new();
    entries.try_reserve(oids.len()).map_err(|why| pack_alloc_error(0, why))?;
    // The external zlib encoder requires a stored allocator. Reuse one block across entries.
    let mut block = CodecVec::new_in(alloc);
    let mut body = Scratch::new();
    let mut delta_buf = Scratch::new();

    // Keep the most recent whole object per kind as a quick OFS_DELTA candidate.
    let mut last_blob: Option<LastBase<'a>> = None;
    let mut last_tree: Option<LastBase<'a>> = None;
    let mut header = [0; 10];
    let mut remaining = MAX_PACK.most_total;

    for &oid in oids {
        let Some(kind) = store.read_object_into(&oid, &mut body)? else {
            return Err(pack_error(crate::offset(out.len()), ErrorKind::ObjectMissing(oid)));
        };
        let entry_start = out.len();
        if crate::offset(body.len()) > MAX_PACK.most_object.min(remaining) {
            return Err(pack_error(crate::offset(entry_start), ErrorKind::BudgetExceeded));
        }
        remaining -= crate::offset(body.len());
        if oid_of(kind, &body) != oid {
            return Err(pack_error(crate::offset(entry_start), ErrorKind::ChecksumMismatch));
        }

        out.try_reserve(20).map_err(|why| pack_alloc_error(entry_start, why))?;
        let mut wrote_delta = false;
        if opts.use_ofs_delta && body.len() >= 64 {
            let cand = match kind {
                ObjectKind::Blob => last_blob.as_ref(),
                ObjectKind::Tree => last_tree.as_ref(),
                ObjectKind::Commit | ObjectKind::Tag => None,
            };
            if let Some(base) = cand {
                if encode_delta(&base.bytes.0, &body, &mut delta_buf)? {
                    let back = crate::offset(entry_start) - base.offset;
                    out.extend_from_slice(pack_entry_header(6, crate::offset(delta_buf.len()), &mut header)?);
                    out.extend_from_slice(ofs_back(back, &mut header)?);
                    zlib_append(&delta_buf, opts.deflate_level, alloc, out, &mut block, most_bytes)?;
                    wrote_delta = true;
                }
            }
        }

        if !wrote_delta {
            out.extend_from_slice(pack_entry_header(kind_to_u8(kind), crate::offset(body.len()), &mut header)?);
            zlib_append(&body, opts.deflate_level, alloc, out, &mut block, most_bytes)?;
            if opts.use_ofs_delta && body.len() <= (4 << 20) {
                let slot = match kind {
                    ObjectKind::Blob => Some(&mut last_blob),
                    ObjectKind::Tree => Some(&mut last_tree),
                    ObjectKind::Commit | ObjectKind::Tag => None,
                };
                if let Some(slot) = slot {
                    let saved = guard(Vec::try_from_slice(&body)
                        .map_err(|why| pack_alloc_error(entry_start, why))?, alloc);
                    *slot = Some(LastBase { offset: crate::offset(entry_start), bytes: saved });
                }
            }
        }

        let mut crc = Crc32::new();
        crc.update(out.get(entry_start..).ok_or(pack_error(crate::offset(entry_start), ErrorKind::Malformed))?);
        entries.push(WrittenPackEntry { oid, offset: crate::offset(entry_start), crc32: crc.finish() });
    }

    Ok(entries)
}

fn zlib_append<'a>(
    input: &[u8],
    level: DeflateLevel,
    alloc: Alloc<'a>,
    out: &mut Vec<u8>,
    block: &mut CodecVec<u8, Alloc<'a>>,
    most_bytes: u64,
) -> Result<(), GitError> {
    let mut enc = ZlibEncoder::new_in(level, alloc);
    let append = |out: &mut Vec<u8>, bytes: &[u8]| {
        if crate::offset(bytes.len()) > most_bytes.saturating_sub(crate::offset(out.len())) {
            return Err(pack_error(crate::offset(out.len()), ErrorKind::BudgetExceeded));
        }
        with alloc = alloc { out.try_extend_from_slice(bytes) }
            .map_err(|why| pack_alloc_error(out.len(), why))
    };
    for chunk in input.chunks(64 << 10) {
        block.clear();
        enc.write(chunk, block).map_err(|why| codec_error(out.len().saturating_add(block.len()), why))?;
        append(out, block)?;
    }
    block.clear();
    enc.finish(block).map_err(|why| codec_error(out.len().saturating_add(block.len()), why))?;
    append(out, block)
}

/// Encodes one Git loose object (`"<kind> <len>\0<body>"`, zlib-compressed) into `out` and
/// returns its exact SHA-1 [`Oid`].
pub fn encode_loose_object<'a>(
    kind: ObjectKind,
    body: &[u8],
    alloc: Alloc<'a>,
    out: &mut Vec<u8>,
) -> Result<Oid, GitError> {
    let kind_str = match kind {
        ObjectKind::Commit => b"commit".as_slice(),
        ObjectKind::Tree => b"tree".as_slice(),
        ObjectKind::Blob => b"blob".as_slice(),
        ObjectKind::Tag => b"tag".as_slice(),
    };
    let mut len_buf = [0u8; 24];
    let len_slice = format_usize_dec(body.len(), &mut len_buf);
    let raw_len = body.len().checked_add(kind_str.len() + len_slice.len() + 2)
        .filter(|len| *len <= (usize::MAX >> 1) && crate::offset(body.len()) <= MAX_PACK.most_object)
        .ok_or(pack_error(0, ErrorKind::BudgetExceeded))?;
    let raw = with alloc = alloc {
        let mut raw = Scratch::new();
        raw.try_reserve(raw_len).map_err(|why| pack_alloc_error(0, why))?;
        raw.extend_from_slice(kind_str);
        raw.push(b' ');
        raw.extend_from_slice(len_slice);
        raw.push(0);
        raw.extend_from_slice(body);
        raw
    };
    let oid = Oid(blaze_sha1::digest(&raw));
    out.clear();
    let mut block = CodecVec::new_in(alloc);
    zlib_append(&raw, DeflateLevel::Fast, alloc, out, &mut block, MAX_PACK.most_total)?;
    Ok(oid)
}

pub(crate) fn format_usize_dec(mut n: usize, buf: &mut [u8]) -> &[u8] {
    let mut at = buf.len();
    for digit in buf.iter_mut().rev() {
        at -= 1;
        let [value, ..] = (n % 10).to_le_bytes();
        *digit = b'0' + value;
        n /= 10;
        if n == 0 {
            return buf.get(at..).unwrap_or_default();
        }
    }
    // A short buffer cannot represent the number. Never return truncated digits.
    &[]
}

// Validate the exact language emitted by write_entries. Every delta points to the
// latest eligible whole blob or tree, so verification retains at most two bases.
fn verify_written(
    bytes: &[u8],
    entries: &[WrittenPackEntry],
    start: u64,
    mut remaining: u64,
    alloc: Alloc<'_>,
) -> Result<u64, GitError> {
    let mut inflated = CodecVec::new_in(alloc);
    let mut result = CodecVec::new_in(alloc);
    // A retained base becomes the next inflate destination by swap, without a body copy.
    let mut bases = [
        (ObjectKind::Blob, None, CodecVec::new_in(alloc)),
        (ObjectKind::Tree, None, CodecVec::new_in(alloc)),
    ];
    let mut pos = 0usize;
    for (i, entry) in entries.iter().enumerate() {
        let at = entry.offset;
        if at != start + crate::offset(pos) {
            return Err(pack_error(at, ErrorKind::Malformed));
        }
        let end = match entries.get(i + 1) {
            Some(next) => next.offset.checked_sub(start)
                .and_then(|n| usize::try_from(n).ok())
                .ok_or(pack_error(at, ErrorKind::Malformed))?,
            None => bytes.len(),
        };
        let raw = bytes.get(pos..end).ok_or(pack_error(at, ErrorKind::Malformed))?;
        let mut crc = Crc32::new();
        crc.update(raw);
        if crc.finish() != entry.crc32 {
            return Err(pack_error(at, ErrorKind::ChecksumMismatch));
        }
        let invalid = |why| pack_error(at, ErrorKind::ObjectStore(why));
        let head = store::entry_head(raw).map_err(invalid)?;
        if matches!(head.base, Base::Whole(_)) && head.size > remaining {
            return Err(pack_error(at, ErrorKind::BudgetExceeded));
        }
        store::inflate_entry(raw, &head, MAX_PACK.most_object, &mut inflated).map_err(invalid)?;
        let actual = match head.base {
            Base::Whole(kind) => {
                remaining -= head.size;
                let oid = oid_of(kind, &inflated);
                if inflated.len() <= (4 << 20) {
                    for (candidate, offset, body) in &mut bases {
                        if *candidate == kind {
                            *offset = Some(at);
                            core::mem::swap(body, &mut inflated);
                            break;
                        }
                    }
                }
                oid
            }
            Base::Ofs { back } => {
                let base = at.checked_sub(back).ok_or(pack_error(at, ErrorKind::Malformed))?;
                let (kind, _, body) = bases.iter().find(|b| b.1 == Some(base))
                    .ok_or(pack_error(at, ErrorKind::Malformed))?;
                store::apply_delta(body, &inflated, remaining.min(16 << 20), &mut result).map_err(invalid)?;
                remaining -= crate::offset(result.len());
                oid_of(*kind, &result)
            }
            Base::Ref { .. } => return Err(pack_error(at, ErrorKind::Malformed)),
        };
        if actual != entry.oid {
            return Err(pack_error(at, ErrorKind::ChecksumMismatch));
        }
        pos = end;
    }
    if pos != bytes.len() {
        return Err(pack_error(start + crate::offset(pos), ErrorKind::Malformed));
    }
    Ok(remaining)
}

/// Generates a standard Git `.idx` version 2 pack index for `pack_bytes` and `entries`
/// (produced by [`write_pack_from_store`]).
pub fn write_pack_index_v2(
    pack_bytes: &[u8],
    entries: &[WrittenPackEntry],
    out: &mut Scratch<'_, u8>,
) -> Result<(), GitError> {
    with alloc = out.alloc() { encode_pack_index(pack_bytes, entries, out) }
}

fn encode_pack_index(
    pack_bytes: &[u8],
    entries: &[WrittenPackEntry],
    out: &mut Vec<u8>,
) -> Result<(), GitError> using alloc: Alloc<'_> {
    let count = crate::index32(verify_pack(pack_bytes, MAX_PACK)?);
    if count != entries.len() {
        return Err(pack_error(8, ErrorKind::Malformed));
    }
    let end = pack_bytes.len() - 20;
    let body = pack_bytes.get(12..end).ok_or(pack_error(12, ErrorKind::Malformed))?;
    verify_written(body, entries, 12, MAX_PACK.most_total, alloc)?;
    let pack_sha = pack_bytes.get(end..).ok_or(pack_error(crate::offset(end), ErrorKind::Malformed))?;

    let mut sorted = Scratch::with_capacity(entries.len());
    sorted.extend_from_iter(entries.iter().enumerate());
    sorted.sort_unstable_by_key(|&(index, entry)| (entry.oid, index));
    if sorted.windows(2).any(|pair| matches!(pair, [a, b] if a.1.oid == b.1.oid)) {
        return Err(pack_error(8, ErrorKind::Malformed));
    }

    out.clear();
    out.extend_from_slice(&[0xff, b't', b'O', b'c']);
    out.extend_from_slice(&2u32.to_be_bytes());

    // 256-entry fanout.
    let mut running = 0u32;
    let mut idx = 0usize;
    for byte in 0..256usize {
        while let Some((_, entry)) = sorted.get(idx) {
            let [first, ..] = entry.oid.0;
            if usize::from(first) > byte {
                break;
            }
            running += 1;
            idx += 1;
        }
        out.extend_from_slice(&running.to_be_bytes());
    }
    // Sorted OIDs.
    for &(_, e) in sorted.iter() {
        out.extend_from_slice(&e.oid.0);
    }
    // CRC-32 per entry.
    for &(_, e) in sorted.iter() {
        out.extend_from_slice(&e.crc32.to_be_bytes());
    }
    // 4-byte offsets + optional 8-byte large offsets.
    let mut large_offsets = Scratch::new();
    for &(_, e) in sorted.iter() {
        if e.offset < 0x8000_0000 {
            let offset: u32 = crate::narrow(e.offset, pack_error(e.offset, ErrorKind::BudgetExceeded))?;
            out.extend_from_slice(&offset.to_be_bytes());
        } else {
            if large_offsets.len() >= 0x8000_0000 {
                return Err(pack_error(e.offset, ErrorKind::BudgetExceeded));
            }
            let lidx: u32 = crate::narrow(large_offsets.len(), pack_error(e.offset, ErrorKind::BudgetExceeded))?;
            large_offsets.push(e.offset);
            out.extend_from_slice(&(0x8000_0000 | lidx).to_be_bytes());
        }
    }
    for loff in large_offsets.iter() {
        out.extend_from_slice(&loff.to_be_bytes());
    }
    out.extend_from_slice(pack_sha);
    let idx_sha = blaze_sha1::digest(out);
    out.extend_from_slice(&idx_sha);
    Ok(())
}

/// Statistics returned by [`unpack_pack_into_store`].
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct UnpackStats {
    pub objects_unpacked: u32,
    pub deltas_resolved: u32,
    pub thin_bases_used: u32,
}

/// Unpacks a Git PACK v2/v3 stream directly into any [`ObjectStore`], supporting BOTH self-
/// contained packs AND thin packs (whose `REF_DELTA` bases already exist in `store`).
///
/// Verifies the trailing PACK SHA-1 checksum and computes/verifies every unpacked object's SHA-1.
pub fn unpack_pack_into_store<'a, S: ObjectStore<'a> + ?Sized>(
    pack: &[u8],
    store: &mut S,
    limits: PackLimits,
    alloc: Alloc<'a>,
) -> Result<UnpackStats, GitError> {
    unpack_pack_into_store_planted(pack, store, limits, alloc, NoPlant)
}

pub fn unpack_pack_into_store_planted<'a, S: ObjectStore<'a> + ?Sized, P: Planted<GitEnginePlant>>(
    pack: &[u8],
    store: &mut S,
    limits: PackLimits,
    alloc: Alloc<'a>,
    plant: P,
) -> Result<UnpackStats, GitError> {
    let count = verify_pack(pack, limits)?;
    let mut sink = GitSink { store, base: Scratch::new_in(alloc) };
    unpack_entries(pack, count, &mut sink, limits, alloc, plant)
}

trait PackSink {
    fn has_base(&self, oid: &Oid) -> bool;
    fn read_base(&mut self, oid: &Oid, at: u64) -> Result<(ObjectKind, &[u8]), GitError>;
    fn write(&mut self, kind: ObjectKind, body: &[u8], at: u64, verify: bool) -> Result<Oid, GitError>;
}

struct GitSink<'s, 'a, S: ?Sized> {
    store: &'s mut S,
    base: Scratch<'a, u8>,
}

impl<'a, S: ObjectStore<'a> + ?Sized> PackSink for GitSink<'_, 'a, S> {
    fn has_base(&self, oid: &Oid) -> bool {
        self.store.has_object(oid)
    }

    fn read_base(&mut self, oid: &Oid, at: u64) -> Result<(ObjectKind, &[u8]), GitError> {
        let kind = (with alloc = self.base.alloc() { self.store.read_object_into(oid, &mut self.base) })?
            .ok_or(pack_error(at, ErrorKind::ObjectMissing(*oid)))?;
        Ok((kind, &self.base))
    }

    fn write(&mut self, kind: ObjectKind, body: &[u8], at: u64, verify: bool) -> Result<Oid, GitError> {
        let expected = verify.then(|| oid_of(kind, body));
        let oid = self.store.write_object(kind, body)?;
        if expected.is_some_and(|want| want != oid) {
            return Err(pack_error(at, ErrorKind::ChecksumMismatch));
        }
        Ok(oid)
    }
}

fn verify_pack(pack: &[u8], limits: PackLimits) -> Result<u32, GitError> {
    if pack.len() < 32 || !pack.starts_with(b"PACK") {
        return Err(pack_error(0, ErrorKind::Malformed));
    }
    let version = pack.get(4..).and_then(crate::read_array).map(u32::from_be_bytes)
        .ok_or(pack_error(4, ErrorKind::Malformed))?;
    if version != 2 && version != 3 {
        return Err(pack_error(4, ErrorKind::UnsupportedVersion(version)));
    }
    let count = pack.get(8..).and_then(crate::read_array).map(u32::from_be_bytes)
        .ok_or(pack_error(8, ErrorKind::Malformed))?;
    let len = crate::index32(count);
    pack_count(len, limits.most_objects)?;
    if crate::offset(pack.len()) > MAX_PACK.most_total {
        return Err(pack_error(0, ErrorKind::BudgetExceeded));
    }

    // Verify trailing 20-byte SHA-1 checksum over the preceding bytes.
    let body_end = pack.len() - 20;
    // One header byte plus at least eight bytes for an empty zlib stream.
    if len > (body_end - 12) / 9 {
        return Err(pack_error(8, ErrorKind::Malformed));
    }
    let mut h = Sha1::new();
    h.update(pack.get(..body_end).ok_or(pack_error(0, ErrorKind::Malformed))?);
    let trailer = pack.get(body_end..).ok_or(pack_error(crate::offset(body_end), ErrorKind::Malformed))?;
    if h.finish().as_slice() != trailer {
        return Err(pack_error(crate::offset(body_end), ErrorKind::ChecksumMismatch));
    }

    Ok(count)
}

fn unpack_entries<'a>(
    pack: &[u8],
    count: u32,
    sink: &mut impl PackSink,
    limits: PackLimits,
    alloc: Alloc<'a>,
    plant: impl Planted<GitEnginePlant>,
) -> Result<UnpackStats, GitError> {
    let limits = PackLimits {
        most_object: limits.most_object.min(MAX_PACK.most_object),
        most_total: limits.most_total.min(MAX_PACK.most_total),
        most_cache: limits.most_cache.min(MAX_PACK.most_cache),
        most_depth: limits.most_depth.min(MAX_PACK.most_depth),
        ..limits
    };
    let body_end = pack.len() - 20;
    // Each delta waits in exactly one list. Resolving a base releases its children
    // with the actual chain depth, independent of entry order.
    let (mut entries, mut ready, mut by_offset, mut by_ref) = with alloc = alloc {
        (
            Scratch::new(),
            Scratch::new(),
            guard(Map::with_capacity(0), alloc),
            guard(Map::with_hasher(BuildKeyHasher::default()), alloc),
        )
    };
    let mut pos = 12usize;
    let mut total_bytes = 0u64;
    let mut cached_delta_bytes = 0u64;
    let mut stats = UnpackStats::default();
    let mut inflated = CodecVec::new_in(alloc);
    let inflate = |start: usize, size: u64, out: &mut CodecVec<u8, Alloc<'a>>| {
        out.clear();
        let zlimits = blaze_deflate::Limits {
            most_out: size,
            most_ratio: blaze_deflate::MAX_RATIO,
            most_header: 0,
        };
        let compressed = pack.get(start..body_end).ok_or(pack_error(crate::offset(start), ErrorKind::Malformed))?;
        let consumed = blaze_deflate::unzlib_prefix(compressed, zlimits, alloc, out)
            .map_err(|error| pack_error(
                crate::offset(start).saturating_add(error.at),
                ErrorKind::ObjectStore(store::StoreWhy::Entry(PackWhy::Inflate(error))),
            ))?;
        if crate::offset(out.len()) != size {
            return Err(pack_error(crate::offset(start), ErrorKind::Malformed));
        }
        Ok(consumed)
    };

    for _ in 0..count {
        if pos >= body_end {
            return Err(pack_error(crate::offset(pos), ErrorKind::Malformed));
        }
        let entry_offset = crate::offset(pos);
        let window = pack.get(pos..body_end).ok_or(pack_error(entry_offset, ErrorKind::Malformed))?;
        let head = store::entry_head(window).map_err(|why| pack_error(entry_offset, ErrorKind::ObjectStore(why)))?;
        if head.size > limits.most_object
            || (matches!(head.base, Base::Whole(_)) && head.size > limits.most_total - total_bytes)
        {
            return Err(pack_error(entry_offset, ErrorKind::BudgetExceeded));
        }
        let start = pos + head.data;
        pos = start + inflate(start, head.size, &mut inflated)?;

        let i = entries.len();
        let next = match head.base {
            Base::Whole(kind) => {
                total_bytes += head.size;
                let oid = sink.write(
                    kind, &inflated, entry_offset, !plant.has(GitEnginePlant::SkipPackOidVerify),
                )?;
                stats.objects_unpacked += 1;
                ready.push_in((Some(entry_offset), oid, 0u16));
                continue;
            }
            Base::Ofs { back } => {
                if back == 0 || back > entry_offset - 12 {
                    return Err(pack_error(entry_offset, ErrorKind::Malformed));
                }
                with alloc = alloc { by_offset.0.insert(entry_offset - back, i) }
            }
            Base::Ref { base } => {
                with alloc = alloc { by_ref.0.insert(base, i) }
            }
        };
        // Only resolved bodies count toward most_total. When scratch cache space
        // runs out, retain the stream offset and reinflate once its base is ready.
        with alloc = alloc {
            let delta = if head.size <= limits.most_cache - cached_delta_bytes {
                cached_delta_bytes += head.size;
                DeltaData::Cached(guard(Vec::from_slice(&inflated), alloc))
            } else {
                DeltaData::InPack { start, size: head.size }
            };
            entries.push(RawEntry { offset: entry_offset, delta, next });
        }
    }

    if pos != body_end {
        return Err(pack_error(crate::offset(pos), ErrorKind::Malformed));
    }

    // External bases are eligible only if present before delta resolution. Whole
    // entries take precedence so a same-pack REF_DELTA isn't counted as thin.
    let mut external = Scratch::new_in(alloc);
    for (&oid, _) in by_ref.0.iter() {
        if sink.has_base(&oid) {
            external.push_in(oid);
        }
    }
    external.sort_unstable();
    let mut result_buf = CodecVec::new_in(alloc);
    loop {
        let (offset, base_oid, depth) = match ready.pop() {
            Some(item) => item,
            None => match external.pop() {
                Some(oid) => (None, oid, 0),
                None => break,
            },
        };
        let ofs = offset.and_then(|at| by_offset.0.remove(&at));
        let refs = by_ref.0.remove(&base_oid);
        if ofs.is_none() && refs.is_none() {
            continue;
        }
        if depth >= limits.most_depth {
            return Err(pack_error(offset.unwrap_or(0), ErrorKind::DepthExceeded { most: limits.most_depth }));
        }
        for mut pending in [ofs, refs] {
            while let Some(i) = pending {
                let entry = entries.get(i).ok_or(pack_error(offset.unwrap_or(0), ErrorKind::Malformed))?;
                pending = entry.next;
                let at = entry.offset;
                let (kind, base) = sink.read_base(&base_oid, at)?;
                if crate::offset(base.len()) > limits.most_object {
                    return Err(pack_error(at, ErrorKind::BudgetExceeded));
                }
                if oid_of(kind, base) != base_oid {
                    return Err(pack_error(at, ErrorKind::ChecksumMismatch));
                }
                let most = limits.most_object.min(limits.most_total - total_bytes);
                let delta: &[u8] = match &entry.delta {
                    DeltaData::Cached(bytes) => &bytes.0,
                    DeltaData::InPack { start, size } => {
                        inflate(*start, *size, &mut inflated)?;
                        &inflated
                    }
                };
                store::apply_delta(base, delta, most, &mut result_buf)
                    .map_err(|why| pack_error(at, ErrorKind::ObjectStore(why)))?;
                total_bytes += crate::offset(result_buf.len());
                let oid = sink.write(kind, &result_buf, at, !plant.has(GitEnginePlant::SkipPackOidVerify))?;
                ready.push_in((Some(at), oid, depth + 1));
                stats.objects_unpacked += 1;
                stats.deltas_resolved += 1;
                if offset.is_none() {
                    stats.thin_bases_used += 1;
                }
            }
        }
    }
    if stats.objects_unpacked != count {
        return Err(pack_error(0, ErrorKind::Malformed));
    }
    Ok(stats)
}

#[derive(Clone, Copy)]
struct ChildMeta {
    b3: B3Id,
    kind: ObjectKind,
    files: u32,
    bytes: u64,
    depth: u16,
}

// A store lookup alone does not bind the returned record to the SHA-1 in a
// parent. Verify both names once, then reuse the checked kind and tree totals.
fn child_meta_for<'a, S: DualObjectStore<'a> + ?Sized>(
    store: &S,
    cache: &mut Map<Oid, ChildMeta, BuildKeyHasher>,
    scratch: &mut Vec<u8>,
    oid: Oid,
    want: ObjectKind,
) -> Result<ChildMeta, GitError> using alloc: Alloc<'a> {
    let meta = if let Some(&meta) = cache.get(&oid) {
        meta
    } else {
        let missing = pack_error(0, ErrorKind::ObjectMissing(oid));
        let b3 = store.sha1_to_b3(&oid).ok_or(missing)?;
        let kind = store.read_canonical_into(&b3, scratch)?.ok_or(missing)?;
        let id = canonical_id(kind, scratch)?;
        if id.sha1 != oid || id.b3 != b3 {
            return Err(pack_error(0, ErrorKind::ChecksumMismatch));
        }
        let (files, bytes) = match kind {
            ObjectKind::Tree => {
                let tree = B3TreeView::parse(scratch)?;
                (tree.subtree_files(), tree.subtree_bytes())
            }
            ObjectKind::Blob => (1, crate::offset(scratch.len())),
            ObjectKind::Commit | ObjectKind::Tag => (0, 0),
        };
        let meta = ChildMeta { b3, kind, files, bytes, depth: 0 };
        cache.insert(oid, meta);
        meta
    };
    if meta.kind != want {
        return Err(pack_error(0, ErrorKind::WrongObjectKind { want, got: meta.kind }));
    }
    Ok(meta)
}

struct DualSink<'s, 'a, S: ?Sized> {
    store: &'s mut S,
    base: Scratch<'a, u8>,
    pending: Scratch<'a, PendingObj<'a>>,
    remaining_pending: u64,
    by_oid: Guarded<'a, Map<Oid, usize, BuildKeyHasher>>,
    child_meta: Guarded<'a, Map<Oid, ChildMeta, BuildKeyHasher>>,
    blobs: u32,
}

impl<'a, S: DualObjectStore<'a> + ?Sized> PackSink for DualSink<'_, 'a, S> {
    fn has_base(&self, oid: &Oid) -> bool {
        self.store.has_sha1(oid)
    }

    fn read_base(&mut self, oid: &Oid, at: u64) -> Result<(ObjectKind, &[u8]), GitError> {
        if let Some(&idx) = self.by_oid.0.get(oid) {
            let obj = self.pending.get(idx).ok_or(pack_error(at, ErrorKind::Malformed))?;
            return Ok((obj.kind, obj.body.0.as_slice()));
        }
        let missing = pack_error(at, ErrorKind::ObjectMissing(*oid));
        let b3 = self.store.sha1_to_b3(oid).ok_or(missing)?;
        let kind = (with alloc = self.base.alloc() { self.store.read_git_body_by_b3(&b3, &mut self.base) })?
            .ok_or(missing)?;
        Ok((kind, &self.base))
    }

    fn write(&mut self, kind: ObjectKind, body: &[u8], at: u64, verify: bool) -> Result<Oid, GitError> {
        let oid = oid_of(kind, body);
        if kind == ObjectKind::Blob {
            let dual = blob_dual_id(body);
            if verify && dual.sha1 != oid {
                return Err(pack_error(at, ErrorKind::ChecksumMismatch));
            }
            self.store.write_raw_dual(dual, kind, body)?;
            with alloc = self.child_meta.1 {
                self.child_meta.0.insert(oid, ChildMeta {
                    b3: dual.b3, kind, files: 1, bytes: crate::offset(body.len()), depth: 0,
                });
            }
            self.blobs += 1;
        } else if !self.by_oid.0.contains_key(&oid) {
            let cost = crate::offset(body.len()) + crate::offset(core::mem::size_of::<PendingObj<'a>>());
            self.remaining_pending = self.remaining_pending.checked_sub(cost)
                .ok_or(pack_error(at, ErrorKind::BudgetExceeded))?;
            let idx = self.pending.len();
            let alloc = self.pending.alloc();
            with alloc = alloc {
                let body = guard(Vec::from_slice(body), alloc);
                self.pending.push(PendingObj { oid, kind, body, visiting: false });
                self.by_oid.0.insert(oid, idx);
            }
        }
        Ok(oid)
    }
}

/// Statistics returned by [`unpack_pack_into_dual_store`].
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct DualUnpackStats {
    pub objects_unpacked: u32,
    pub blobs_unpacked: u32,
    pub trees_unpacked: u32,
    pub commits_unpacked: u32,
    pub tags_unpacked: u32,
    pub deltas_resolved: u32,
    pub thin_bases_used: u32,
}

/// 2-pass streaming Git PACK v2/v3 ingest directly into any [`DualObjectStore`]:
/// - **Pass 1**: verifies pack SHA-1 trailer, inflates/resolves every object & delta, and
///   immediately dual-hashes (`file_b3` + SHA-1) and persists blobs while bytes are hot in L1.
/// - **Pass 2**: topologically closes trees (translating Git `TreeIter` entries into canonical
///   `B3Tree`s with exact `(child_b3, child_sha1)`), commits (preserving extra headers verbatim),
///   and annotated tags.
pub fn unpack_pack_into_dual_store<'a, S: DualObjectStore<'a> + ?Sized>(
    pack: &[u8],
    store: &mut S,
    limits: PackLimits,
    alloc: Alloc<'a>,
) -> Result<DualUnpackStats, GitError> {
    unpack_pack_into_dual_store_planted(pack, store, limits, alloc, NoPlant)
}

pub fn unpack_pack_into_dual_store_planted<'a, S: DualObjectStore<'a> + ?Sized, P: Planted<GitEnginePlant>>(
    pack: &[u8],
    store: &mut S,
    limits: PackLimits,
    alloc: Alloc<'a>,
    plant: P,
) -> Result<DualUnpackStats, GitError> {
    let count = verify_pack(pack, limits)?;
    let mut sink = with alloc = alloc {
        DualSink {
            store,
            base: Scratch::new(),
            pending: Scratch::new(),
            // Only non-blobs survive the streaming pass. Bound retained bodies
            // and descriptors independently of the much larger disk pack limit.
            remaining_pending: PackLimits::SHIPPED.most_total,
            by_oid: guard(Map::with_hasher(BuildKeyHasher::default()), alloc),
            child_meta: guard(Map::with_hasher(BuildKeyHasher::default()), alloc),
            blobs: 0,
        }
    };
    let unpacked = unpack_entries(pack, count, &mut sink, limits, alloc, plant)?;
    let DualSink {
        store, pending: mut pending_non_blobs, by_oid: pending_by_oid, mut child_meta, blobs, ..
    } = sink;
    let mut stats = DualUnpackStats {
        objects_unpacked: unpacked.objects_unpacked,
        blobs_unpacked: blobs,
        deltas_resolved: unpacked.deltas_resolved,
        thin_bases_used: unpacked.thin_bases_used,
        ..DualUnpackStats::default()
    };

    // Iterative postorder visits each object and edge at most twice, even for
    // newest-first histories. Revisiting an active ancestor is a cycle.
    with alloc = alloc {
        let mut stack = Scratch::new();
        let mut scratch = Scratch::new();
        let mut tree_buf = Scratch::new();
        let mut parents = Scratch::new();
        for root in 0..pending_non_blobs.len() {
            stack.push((root, false));
            while let Some((i, expanded)) = stack.pop() {
                let obj = pending_non_blobs.get_mut(i).ok_or(pack_error(0, ErrorKind::Malformed))?;
                if child_meta.0.contains_key(&obj.oid) {
                    continue;
                }
                if !expanded {
                    if obj.visiting {
                        return Err(pack_error(0, ErrorKind::RefCycle));
                    }
                    obj.visiting = true;
                    stack.push((i, true));
                    let mut schedule = |oid: Oid| {
                        if let Some(&child) = pending_by_oid.0.get(&oid) {
                            stack.push_in((child, false));
                        }
                    };
                    match obj.kind {
                        ObjectKind::Tree => {
                            let mut iter = TreeIter::new(obj.oid, &obj.body.0);
                            while let Some(e) = iter.next_entry()? {
                                if e.is_dir() {
                                    schedule(e.oid);
                                }
                            }
                        }
                        ObjectKind::Commit => {
                            let commit = parse_commit(obj.oid, &obj.body.0)?;
                            schedule(commit.tree);
                            for parent in commit.parents() {
                                schedule(parent);
                            }
                        }
                        ObjectKind::Tag => schedule(parse_tag(obj.oid, &obj.body.0)?.object),
                        ObjectKind::Blob => return Err(pack_error(0, ErrorKind::Malformed)),
                    }
                    continue;
                }
                let mut files = 0u32;
                let mut bytes = 0u64;
                let mut depth = 0u16;
                let dual = match obj.kind {
                    ObjectKind::Tree => {
                        let mut iter = TreeIter::new(obj.oid, &obj.body.0);
                        let mut build = Scratch::new();
                        while let Some(e) = iter.next_entry()? {
                            let (child_b3, subtree_files, subtree_bytes) = if e.mode == 0o160000 {
                                (gitlink_b3(e.oid), 1, 0)
                            } else {
                                let want = if e.is_dir() { ObjectKind::Tree } else { ObjectKind::Blob };
                                let child = child_meta_for(store, &mut child_meta.0, &mut scratch, e.oid, want)?;
                                depth = depth.max(child.depth);
                                (child.b3, child.files, child.bytes)
                            };
                            files = files.checked_add(subtree_files)
                                .ok_or(pack_error(0, ErrorKind::BudgetExceeded))?;
                            bytes = bytes.checked_add(subtree_bytes)
                                .ok_or(pack_error(0, ErrorKind::BudgetExceeded))?;
                            build.push(B3TreeBuildEntry {
                                mode: e.mode, name: e.name, child_b3, child_sha1: e.oid,
                                subtree_files, subtree_bytes,
                            });
                        }
                        if depth >= MAX_TREE_DEPTH {
                            return Err(pack_error(0, ErrorKind::DepthExceeded { most: MAX_TREE_DEPTH }));
                        }
                        depth += 1;
                        let dual = encode_b3_tree_into_planted(&build, &mut tree_buf, plant)?;
                        if !plant.has(GitEnginePlant::WrongTreeSortOrder) && dual.sha1 != obj.oid {
                            return Err(GitError {
                                file: GitFile::TreeObject(obj.oid), at: 0, kind: ErrorKind::ChecksumMismatch,
                            });
                        }
                        store.write_raw_dual(dual, ObjectKind::Tree, &tree_buf)?;
                        stats.trees_unpacked += 1;
                        dual
                    }
                    ObjectKind::Commit => {
                        let commit = parse_commit(obj.oid, &obj.body.0)?;
                        let tree = child_meta_for(store, &mut child_meta.0, &mut scratch, commit.tree, ObjectKind::Tree)?;
                        parents.clear();
                        for parent in commit.parents() {
                            let meta = child_meta_for(store, &mut child_meta.0, &mut scratch, parent, ObjectKind::Commit)?;
                            parents.push(meta.b3);
                        }
                        let input = B3CommitInput {
                            tree_b3: tree.b3, parent_b3s: &parents, raw_git_commit: &obj.body.0,
                        };
                        let dual = store.write_commit_planted(&input, alloc, plant)?;
                        if !plant.has(GitEnginePlant::DropCommitExtraHeaders) && dual.sha1 != obj.oid {
                            return Err(GitError {
                                file: GitFile::CommitObject(obj.oid), at: 0, kind: ErrorKind::ChecksumMismatch,
                            });
                        }
                        stats.commits_unpacked += 1;
                        dual
                    }
                    ObjectKind::Tag => {
                        let tag = parse_tag(obj.oid, &obj.body.0)?;
                        let target = child_meta_for(store, &mut child_meta.0, &mut scratch, tag.object, tag.target_kind)?;
                        if target.kind == ObjectKind::Tag {
                            depth = target.depth;
                        }
                        if depth >= 16 {
                            return Err(pack_error(0, ErrorKind::RefCycle));
                        }
                        depth += 1;
                        let input = B3TagInput { target_b3: target.b3, raw_git_tag: &obj.body.0 };
                        let dual = store.write_tag(&input, alloc)?;
                        if dual.sha1 != obj.oid {
                            return Err(GitError {
                                file: GitFile::TagObject(obj.oid), at: 0, kind: ErrorKind::ChecksumMismatch,
                            });
                        }
                        stats.tags_unpacked += 1;
                        dual
                    }
                    ObjectKind::Blob => return Err(pack_error(0, ErrorKind::Malformed)),
                };
                child_meta.0.insert(obj.oid, ChildMeta {
                    b3: dual.b3, kind: obj.kind, files, bytes, depth,
                });
                obj.body.0.clear();
            }
        }
    }
    Ok(stats)
}

/// Git PACK v2 exporter directly from any [`DualObjectStore`].
///
/// Reads raw blob payloads directly, reconstructs Git trees on the fly from `B3TreeView`, and
/// verifies every reconstructed Git body against the requested SHA-1 OID.
pub fn export_pack_from_dual_store<'a, S: DualObjectStore<'a> + ?Sized>(
    store: &S,
    oids: &[Oid],
    opts: PackWriteOpts,
    alloc: Alloc<'a>,
    out: &mut Vec<u8>,
) -> Result<Scratch<'a, WrittenPackEntry>, GitError> {
    let git_view = DualAsGitStore::new(store);
    write_pack_from_store_planted(&git_view, oids, opts, alloc, out, NoPlant)
}
